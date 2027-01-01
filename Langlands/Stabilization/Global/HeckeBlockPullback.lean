import Langlands.Stabilization.Global.HeckeBlockProjection
import Langlands.Stabilization.Global.HeckeTermProof
import Langlands.Stabilization.Global.HeckeLocalCharacter

/-! # Spherical pullback and separation on symmetric tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5500
open scoped CategoryTheory.MonObj Classical NumberField
open Filter Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.TraceFormula.TwistedDiscrete

namespace Langlands.Stabilization.Global
open HeckeSpectrum HeckeBlockComposite HeckeBlockProjection
universe u

namespace HeckeBlockPullback
variable {F : Type} [Field F] [NumberField F] {X Y Z : HeckeStage F}
  {V : Finset (FinitePlace F)} {v : FinitePlace F}

abbrev Local (Y : HeckeStage F) (v : FinitePlace F) := PlaceGroupPoints F Y.G (.inr v)

/-- A map of global classes with finite spherical pullbacks of double cosets.
The exceptional set for evaluation may depend on the family. -/
structure Pullback (Y Z : HeckeStage F) where
  q : ↥(Y.U.CA Y.D) → Z.U.CA Z.D
  bad : Finset (FinitePlace F)
  pull : ∀ v ∉ bad, Local Z v → (Local Y v →₀ ℂ)
  eval : ∀ {V : Finset (FinitePlace F)} (a : Y.U.CAAt Y.D V)
    (b : HeckeBlockMatrices.Family Z (q (classOf a))),
    ∀ᶠ v in cofinite, ∀ hv : v ∉ bad, ∀ ha : v ∉ V, ∀ hb : v ∉ b.level, ∀ g,
      Z.U.eval v (b.a.val.value v hb) g =
        Finsupp.linearCombination ℂ (Y.U.eval v (a.val.value v ha)) (pull v hv g)

namespace Pullback

def single (T : HeckeTransfer Y.U Y.D Z.U Z.D) : Pullback Y Z where
  q := T.transfer.val
  bad := T.bad
  pull := T.pull
  eval := by
    intro V a b
    obtain ⟨U, W, d, e, hd, he, hm⟩ := (T.transfer.property (classOf a) _).mp rfl
    have hd' : ∀ᶠ v in cofinite, ∀ hu : v ∉ U, ∀ ha : v ∉ V,
        d.value v hu = a.val.value v ha := Quotient.exact hd
    have he' : ∀ᶠ v in cofinite, ∀ hw : v ∉ W, ∀ hb : v ∉ b.level,
        e.value v hw = b.a.val.value v hb :=
      Quotient.exact (he.trans (congrArg Subtype.val b.eq.symm))
    unfold HeckeTransfer.Matches at hm
    filter_upwards [hd', he', hm, U.finite_toSet.compl_mem_cofinite,
      W.finite_toSet.compl_mem_cofinite] with v ed ee h hu hw hv ha hb g
    rw [← ee hw hb, T.satake v hv _ _ (h hv hu hw) g, ed hu ha]
    rfl

def comp (T : Pullback X Z) (S : Pullback Y X) : Pullback Y Z where
  q := T.q ∘ S.q
  bad := T.bad ∪ S.bad
  pull v hv g := Finsupp.linearCombination ℂ (S.pull v (fun h => hv (Finset.mem_union_right _ h)))
    (T.pull v (fun h => hv (Finset.mem_union_left _ h)) g)
  eval := by
    intro V a b
    obtain ⟨d⟩ := HeckeBlockMatrices.Family.exists_rep (Z := X) (S.q (classOf a))
    have eb : b.a.val.toClass = (T.q (classOf d.a)).val := by
      rw [d.eq]
      exact congrArg Subtype.val b.eq
    let e : HeckeBlockMatrices.Family Z (T.q (classOf d.a)) :=
      ⟨b.level, b.a, Subtype.ext eb⟩
    filter_upwards [T.eval d.a e, S.eval a d, d.level.finite_toSet.compl_mem_cofinite]
      with v ht hs hd hv ha hb g
    have hT : v ∉ T.bad := fun h => hv (Finset.mem_union_left _ h)
    have hS : v ∉ S.bad := fun h => hv (Finset.mem_union_right _ h)
    rw [show Z.U.eval v (b.a.val.value v hb) g = _ from ht hT hd hb g]
    rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply ℂ (v := S.pull v hS)]
    simp only [Finsupp.sum, map_sum, map_smul, hs hS ha hd]

end Pullback

variable {σ : HeckeData.Symmetries F Y.G}

/-- Invariance of a finite weighted sum on the right coset space. -/
def Invariant (σ : HeckeData.Symmetries F Y.G) (p : Local Y v →₀ ℂ)
    (r : Local Y v → Finset (Local Y v)) : Prop :=
  ∀ φ : Local Y v → ℂ, (∀ z k, k ∈ Y.U.K v → φ (z * k) = φ z) →
    p.sum (fun y c => c * ∑ z ∈ r y, φ (σ (.inr v) z)) =
      p.sum (fun y c => c * ∑ z ∈ r y, φ z)

private theorem move {f : Y.Level V} (hf : f ∈ tests Y σ V)
    (w : Place F) (x y : AdelicGroupPoints F Y.G)
    (hy : atPlace F Y.G w y = σ w (atPlace F Y.G w x))
    (ho : ∀ i, i ≠ w → atPlace F Y.G i y = atPlace F Y.G i x)
    (z : Local Y v) :
    f.val ((ofPlace F Y.G (.inr v) (if w = .inr v then σ (.inr v) z else z))⁻¹ * y) =
      f.val ((ofPlace F Y.G (.inr v) z)⁻¹ * x) := by
  have h : f.val ∈ Y.D.symmetric σ := hf
  apply h.2 w
  · by_cases e : w = .inr v
    · subst w
      simp only [ite_true, map_mul, map_inv, atPlace_ofPlace_same, hy]
    · rw [map_mul, map_inv, atPlace_ofPlace_of_ne _ _ _ _ e, inv_one, one_mul,
        map_mul, map_inv, atPlace_ofPlace_of_ne _ _ _ _ e, inv_one, one_mul, hy]
  · intro i hi
    rw [map_mul, map_inv, map_mul, map_inv, ho i hi]
    by_cases e : w = .inr v
    · subst w
      rw [atPlace_ofPlace_of_ne _ _ _ _ hi, atPlace_ofPlace_of_ne _ _ _ _ hi]
    · rw [ite_eq_right e]

variable {p : Local Y v →₀ ℂ} {r : Local Y v → Finset (Local Y v)}

theorem Invariant.preserves (hi : Invariant σ p r) (hv : v ∉ V)
    (hr : ∀ y ∈ p.support, IsDoubleCosetTransversal (Y.U.K v).toSubgroup y (r y))
    {f g : Y.Level V} (hf : f ∈ tests Y σ V)
    (hg : g.val = convolve (Y.U.pulledTest hv p r hr) f.val) : g ∈ tests Y σ V := by
  refine show g.val ∈ Y.D.symmetric σ from ⟨g.property.1, ?_⟩
  intro w x y hy ho
  rw [hg, convolve_pulledTest]
  simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, atOnePlace_eq_ofPlace]
  by_cases e : w = .inr v
  · let φ := fun z : Local Y v => f.val ((ofPlace F Y.G (.inr v) z)⁻¹ * y)
    have hφ : ∀ z k, k ∈ Y.U.K v → φ (z * k) = φ z := by
      intro z k hk
      dsimp only [φ]
      rw [map_mul, mul_inv_rev, mul_assoc]
      rw [← map_inv]
      exact (f.property.2 _ (Y.U.ofPlace_mem_outside hv ((Y.U.K v).inv_mem hk)) _).1
    refine (hi φ hφ).symm.trans ?_
    refine Finset.sum_congr rfl fun b _ => congrArg (p b * ·) ?_
    exact Finset.sum_congr rfl fun z _ => by simpa only [φ, ite_eq_left e] using move hf w x y hy ho z
  · refine Finset.sum_congr rfl fun b _ => congrArg (p b * ·) ?_
    exact Finset.sum_congr rfl fun z _ => by simpa only [ite_eq_right e] using move hf w x y hy ho z

variable {K : Type} [Field K] [NumberField K] [Algebra F K] {A : CuspidalData.{u}}
  {R : HeckeRanks F K A} {N : ℕ} {H : Rows R N Y σ} (T : Pullback Y Z)
  (U : Parts H V)

/-- Symmetry of the local right coset sum and diagonal action of the
pulled double cosets on level coefficients of the lower tensors. -/
def Compatible : Prop :=
  ∀ᶠ v in cofinite, ∀ h : v ∉ T.bad, ∀ hv : v ∉ V, ∀ g : Local Z v,
    let p := T.pull v h g
    ∃ (r : Local Y v → Finset (Local Y v))
      (hr : ∀ y ∈ p.support, IsDoubleCosetTransversal (Y.U.K v).toSubgroup y (r y)),
      Invariant σ p r ∧ ∀ f u : Y.Level V, f ∈ tests Y σ V →
        u.val = convolve (Y.U.pulledTest hv p r hr) f.val → ∀ i a,
        U i u a = Finsupp.linearCombination ℂ (Y.U.eval v (a.val.value v hv)) p * U i f a

variable {T U}

theorem Compatible.separate (h : Compatible T U) (a b : Y.U.CAAt Y.D V)
    (hne : T.q (classOf a) ≠ T.q (classOf b)) :
    ∃ k : Y.U.SphericalTest V, transform k a.val ≠ transform k b.val ∧
      ∀ f g : Y.Level V, f ∈ tests Y σ V → g.val = convolve k f.val →
        g ∈ tests Y σ V ∧ ∀ i d, U i g d = transform k d.val * U i f d := by
  by_contra hx
  apply hne
  obtain ⟨d⟩ := HeckeBlockMatrices.Family.exists_rep (Z := Z) (T.q (classOf a))
  obtain ⟨e⟩ := HeckeBlockMatrices.Family.exists_rep (Z := Z) (T.q (classOf b))
  rw [← d.eq, ← e.eq]
  apply Subtype.ext
  apply Quotient.sound
  change ∀ᶠ v in cofinite, ∀ hd : v ∉ d.level, ∀ he : v ∉ e.level,
    d.a.val.value v hd = e.a.val.value v he
  unfold Compatible at h
  filter_upwards [h, T.eval a d, T.eval b e, T.bad.finite_toSet.compl_mem_cofinite,
    V.finite_toSet.compl_mem_cofinite] with v hc ha hb ht hv hd he
  apply Z.U.separates v (fun h => hd (d.a.val.good h))
  funext g
  rw [ha ht hv hd g, hb ht hv he g]
  obtain ⟨r, hr, hi, hu⟩ := hc ht hv g
  by_contra hn
  refine hx ⟨Y.U.pulledTest hv (T.pull v ht g) r hr, ?_, fun f u hf hg =>
    ⟨hi.preserves hv hr hf hg, fun i x => ?_⟩⟩
  · rw [transform_pulledTest, transform_pulledTest]
    exact hn
  · rw [transform_pulledTest]
    exact hu f u hf hg i x

/-- The level decomposition and the transferred label are sufficient
when the local pullback acts compatibly. -/
theorem Compatible.display (h : Compatible T U)
    (hs : ∀ g : Y.Level V, ∀ hg : g ∈ tests Y σ V, ∀ i : Index H,
      (U i g).sum (fun _ z => z) = H.value ⟨g.val, hg⟩ i.1 i.2)
    (hl : ∀ g : Y.Level V, g ∈ tests Y σ V → ∀ i : Index H,
      ∀ a ∈ (U i g).support, T.q (classOf a) = T.q i.1)
    (s : Finset (Y.U.CAAt Y.D V)) : Display H T.q U s :=
  ⟨hs, hl, fun a _ b _ => h.separate a b⟩

end HeckeBlockPullback
open HeckeBlockPullback

/-- Spherical pullback for a single transfer or a composite supplies
the separating actions in symmetric projection. -/
def HeckeBlockPullbackStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {K : Type} [Field K] [NumberField K] [Algebra F K]
    {A : CuspidalData.{u}} {N : ℕ} {Y Z : HeckeStage F} {R : HeckeRanks F K A}
    {σ : HeckeData.Symmetries F Y.G} (H : Rows R N Y σ) (T : Pullback Y Z)
    {V : Finset (FinitePlace F)} (U : Parts H V),
    Compatible T U →
    (∀ a b : Y.U.CAAt Y.D V, T.q (classOf a) ≠ T.q (classOf b) →
      ∃ k : Y.U.SphericalTest V, transform k a.val ≠ transform k b.val ∧
        ∀ f g : Y.Level V, f ∈ tests Y σ V → g.val = convolve k f.val →
          g ∈ tests Y σ V ∧ ∀ i d, U i g d = transform k d.val * U i f d) ∧
    ((∀ g : Y.Level V, ∀ hg : g ∈ tests Y σ V, ∀ i : Index H,
        (U i g).sum (fun _ z => z) = H.value ⟨g.val, hg⟩ i.1 i.2) →
      (∀ g : Y.Level V, g ∈ tests Y σ V → ∀ i : Index H,
        ∀ a ∈ (U i g).support, T.q (classOf a) = T.q i.1) →
      ∀ s : Finset (Y.U.CAAt Y.D V), Display H T.q U s)

end Langlands.Stabilization.Global
