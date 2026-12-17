import Langlands.Covering.KazhdanPatterson.KPMixedWordMoments
import Langlands.Covering.KazhdanPatterson.KPBlockWordExpansion

/-! # Removing a continuous contribution at one good place -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option Elab.async false
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Unramified Langlands.BaseChange KPSphericalCuspidalFamily
open CompletionPadic NumberField IsDedekindDomain _root_.MeasureTheory Filter
open scoped ComplexConjugate Classical

variable {K : Type} [Field K] [NumberField K] {V : Finset (Global.FinitePlace K)} {r : ℕ}
local notation "W" => {v // v ∉ V}
local notation "Letter" => W × Fin (r+2) × Bool
local notation "Word" => List (Letter)
local notation "P" => W → Eigenvalues (r+1)

/-- A discrete word expansion with bounds on the support, without any
identification of its parameters as isobaric. -/
def KPAtomicWordExpansion (V : Finset (Global.FinitePlace K)) (r : ℕ)
    (F : List ({v // v ∉ V} × Fin (r+2) × Bool) → ℂ) : Prop :=
  ∃ (I : Type) (c : I → ℂ) (z : I → {v // v ∉ V} → Eigenvalues (r+1)),
    (∀ w : {v // v ∉ V}, ∀ j : Fin (r+2), ∃ M : ℝ, ∀ i, c i ≠ 0 →
      ‖standardHeckeScalar (padicField w.val) (z i w) j‖ ≤ M) ∧
    ∀ l, HasSum (fun i => c i * (l.map (heckeLetters (z i))).prod) (F l)

/-- An integral word expansion with bounded scalar coordinates at `w` and
zero mass on each single Satake parameter at `w` on the support of the density. -/
def KPDiffuseWordExpansion (V : Finset (Global.FinitePlace K)) (r : ℕ) (w : {v // v ∉ V})
    (F : List ({v // v ∉ V} × Fin (r+2) × Bool) → ℂ) : Prop :=
  ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (d : X → ℂ)
      (u : X → {v // v ∉ V} → Eigenvalues (r+1)),
    (∀ j : Fin (r+2), ∃ M : ℝ, ∀ᵐ x ∂μ,
      ‖standardHeckeScalar (padicField w.val) (u x w) j‖ ≤ M) ∧
    (∀ a, ∀ᵐ x ∂μ, d x ≠ 0 → u x w ≠ a) ∧
    ∀ l, Integrable (fun x => d x * (l.map (heckeLetters (u x))).prod) μ ∧
      (∫ x, d x * (l.map (heckeLetters (u x))).prod ∂μ) = F l

variable {F G : List ({v // v ∉ V} × Fin (r+2) × Bool) → ℂ} {w : {v // v ∉ V}}
  {R : ∀ (s : ℕ) (U : Finset (Global.FinitePlace K)), ({v // v ∉ U} → Eigenvalues (s+1)) → Prop}

namespace KPAtomicWordExpansion

theorem sub (h : KPAtomicWordExpansion V r F) (h' : KPAtomicWordExpansion V r G) :
    KPAtomicWordExpansion V r (fun l => F l - G l) := by
  obtain ⟨I,c,z,hb,hs⟩ := h
  obtain ⟨J,d,u,hb',hs'⟩ := h'
  let q := Sum.elim c (-d)
  let p := Sum.elim z u
  refine ⟨I ⊕ J, q, p, ?_, fun l => ?_⟩
  · intro v j
    obtain ⟨a,ha⟩ := hb v j
    obtain ⟨b,hb⟩ := hb' v j
    refine ⟨max a b, ?_⟩
    rintro (i|i) hi
    · exact (ha i hi).trans (le_max_left _ _)
    · exact (hb i (by simpa [q] using hi)).trans (le_max_right _ _)
  · simp only [sub_eq_add_neg]
    refine HasSum.sum (f := fun i => q i * (l.map (heckeLetters (p i))).prod) (hs l) ?_
    exact (hs' l).neg.congr_fun fun i => neg_mul _ _

theorem mul_left (h : KPAtomicWordExpansion V r F) (a : ℂ) :
    KPAtomicWordExpansion V r (fun l => a * F l) := by
  obtain ⟨I,c,z,hb,hs⟩ := h
  refine ⟨I,fun i => a * c i,z,?_,fun l => ?_⟩
  · intro v j
    obtain ⟨b,hb⟩ := hb v j
    exact ⟨b,fun i hi => hb i (right_ne_zero_of_mul hi)⟩
  · simpa only [mul_assoc] using (hs l).mul_left a

/-- The intersection of the discrete and diffuse classes consists of the
zero word function. All unconjugated standard letters at one place suffice. -/
theorem eq_zero (h : KPAtomicWordExpansion V r F) (h' : KPDiffuseWordExpansion V r w F) :
    F = 0 := by
  obtain ⟨I,c,z,hb,hs⟩ := h
  obtain ⟨X,m,μ,d,u,hu,ha,hi⟩ := h'
  let S := Function.support c
  let y (i : S) := heckeLetters (z i.val)
  let t (x : X) := heckeLetters (u x)
  have hs' (l : Word) : HasSum (fun i : S => c i.val * (l.map (y i)).prod) (F l) := by
    refine (Subtype.val_injective.hasSum_iff (g := (Subtype.val : S → I))
      (f := fun i => c i * (l.map (heckeLetters (z i))).prod) ?_).mpr (hs l)
    intro i hi
    have hc : c i = 0 := Classical.byContradiction fun hn => hi ⟨⟨i,hn⟩,rfl⟩
    rw [hc, zero_mul]
  have hm : KPMixedWordMoments μ y t (fun i => c i.val) d := by
    intro l
    refine ⟨(hi l).1, ?_⟩
    rw [show (∫ x, d x * (l.map (t x)).prod ∂μ) = F l from (hi l).2]
    exact hs' l
  let letter (j : Fin (r+2)) : Letter := (w,j,false)
  let T := Finset.univ.image letter
  let σ : Letter → Letter := fun k => (k.1,k.2.1,true)
  choose A hA using hb w
  choose B hB using hu
  let M : Letter → ℝ := fun k => max (A k.2.1) (B k.2.1)
  funext l
  refine (hs' l).unique (hm.hasSum_zero T M σ ?_ ?_ ?_ l)
  · intro i k hk
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk
    exact ⟨(hA j i.val i.property).trans (le_max_left _ _), rfl⟩
  · filter_upwards [ae_all_iff.mpr hB] with x hx
    intro k hk
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk
    exact ⟨(hx j).trans (le_max_right _ _), rfl⟩
  · intro i
    filter_upwards [ha (z i.val w)] with x hx
    intro hd he
    apply hx hd
    apply eq_of_standardHeckeScalar_eq (padicField w.val)
    intro j
    exact he (letter j) (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem eq_of_diffuse_sub (h : KPAtomicWordExpansion V r F) (h' : KPAtomicWordExpansion V r G)
    (hd : KPDiffuseWordExpansion V r w (fun l => F l - G l)) : F = G :=
  sub_eq_zero.mp ((h.sub h').eq_zero hd)

end KPAtomicWordExpansion

variable [CompactSpace (AdeleQuotient K)]

theorem KPBlockWordExpansion.atomic (h : KPBlockWordExpansion R V r F) :
    KPAtomicWordExpansion V r F := by
  obtain ⟨I,c,z,hb,hs,-⟩ := h
  exact ⟨I,c,z,hb,hs⟩

theorem KPSphericalCuspidalFamily.CoverWordSpectrum.atomic {X : Type} {n : ℕ}
    {e : ∀ v : HeightOneSpectrum (𝓞 K), FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
    {L : KPSphericalCuspidalFamily n r e V → X → Prop} {b : X → ℂ} {u : X → P}
    (h : CoverWordSpectrum L b u F) : KPAtomicWordExpansion V r F :=
  ⟨X,b,u,h.1,h.2.1⟩

/-- Remove a diffuse term from a discrete comparison with proper block corrections. -/
theorem KPBlockWordExpansion.of_diffuse (h : KPAtomicWordExpansion V r F)
    (hg : KPBlockWordExpansion R V r G)
    (hd : KPDiffuseWordExpansion V r w (fun l => F l - G l)) : KPBlockWordExpansion R V r F :=
  (h.eq_of_diffuse_sub hg.atomic hd).symm ▸ hg

end Langlands.KazhdanPatterson
