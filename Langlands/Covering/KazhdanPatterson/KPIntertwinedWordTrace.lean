import Langlands.Covering.KazhdanPatterson.KPRotatingRoot
import Langlands.Analysis.OperatorTraceProof

/-! # Convergence of continuous terms with an intertwining operator -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

open MeasureTheory Filter
open scoped Classical

namespace Langlands.KazhdanPatterson

open Langlands.Unramified Langlands.Global Langlands.BaseChange KPSphericalCuspidalFamily CompletionPadic
open Langlands.Analysis.OperatorIdeals

section Trace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {D : Type*} (A B : H →L[ℂ] H) (Y : D → H →L[ℂ] H)

/-- The spherical word acts on the test range before the intertwining operator. -/
def kpIntertwinedWordTrace (l : List D) : ℂ :=
  operatorTrace (B ∘L (l.map Y).prod ∘L A)

theorem kpIntertwinedWordTrace_eq (h : IsTraceClass (B ∘L A)) (z : D → ℂ)
    (hz : ∀ w x, Y w (A x) = z w • A x) (l : List D) :
    kpIntertwinedWordTrace A B Y l = operatorTrace (B ∘L A) * (l.map z).prod := by
  have hp (x : H) : (l.map Y).prod (A x) = (l.map z).prod • A x := by
    induction l with
    | nil => simp
    | cons w l ih =>
      simp only [List.map_cons, List.prod_cons]
      change Y w ((l.map Y).prod (A x)) = _
      rw [ih, map_smul, hz, smul_smul, mul_comm]
  have he : B ∘L (l.map Y).prod ∘L A = (l.map z).prod • (B ∘L A) := by
    ext1 x
    change B ((l.map Y).prod (A x)) = _
    rw [hp, map_smul]
    rfl
  rw [kpIntertwinedWordTrace, he, operatorTrace_smul _ _ h, mul_comm]

theorem norm_le_of_intertwinedTrace_ne_zero (h : operatorTrace (B ∘L A) ≠ 0)
    {Y : H →L[ℂ] H} {z : ℂ} (hz : ∀ x, Y (A x) = z • A x) : ‖z‖ ≤ ‖Y‖ := by
  obtain ⟨x,hx⟩ : ∃ x, A x ≠ 0 := by
    by_contra! hn
    have : B ∘L A = 0 := by ext1 x; simp [hn]
    exact h (by rw [this, operatorTrace_zero])
  have hy := Y.le_opNorm (A x)
  rw [hz, norm_smul] at hy
  exact le_of_mul_le_mul_right hy (norm_pos_iff.mpr hx)

end Trace

section Series

variable {J : Type} [Countable J] {E : J → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
  [∀ i, LocallyCompactSpace (E i)]
  {K : Type} [Field K] [NumberField K] {V : Finset (Global.FinitePlace K)} {r : ℕ}
  {w : {v // v ∉ V}}
local notation "W" => {v // v ∉ V}
local notation "Letter" => W × Fin (r+2) × Bool
local notation "Word" => List (Letter)

/-- An estimate on the nonzero locus of the density suffices. The values
of the Satake family elsewhere may be replaced by a fixed parameter. -/
theorem KPDiffuseWordExpansion.of_supported_bounds (μ : ∀ i, Measure (E i))
    [∀ i, (μ i).IsAddHaarMeasure] (d : ∀ i, E i → ℂ) (u : ∀ i, E i → W → Eigenvalues (r+1))
    (hm : ∀ v : W, ∀ j : Fin (r+2), ∀ i,
      AEStronglyMeasurable (fun x => standardHeckeScalar (padicField v.val) (u i x v) j) (μ i))
    (hb : ∀ v : W, ∀ j : Fin (r+2), ∃ M : ℝ, ∀ i, ∀ᵐ x ∂μ i, d i x ≠ 0 →
      ‖standardHeckeScalar (padicField v.val) (u i x v) j‖ ≤ M)
    (ha : ∀ i, KPRotatingRoot (μ i) (d i) (fun x => u i x w))
    (hd : ∀ i, Integrable (d i) (μ i)) (hs : Summable fun i => ∫ x, ‖d i x‖ ∂μ i)
    {F : Word → ℂ}
    (he : ∀ l, (∑' i, ∫ x, d i x * (l.map (heckeLetters (u i x))).prod ∂μ i) = F l) :
    KPDiffuseWordExpansion V r w F := by
  let p : Eigenvalues (r+1) := Eigenvalues.ofTuple (fun _ => 1)
  let f := fun i => (hd i).aestronglyMeasurable.mk (d i)
  let t := fun i x v => if f i x = 0 then p else u i x v
  have hf (i : J) : d i =ᵐ[μ i] f i := (hd i).aestronglyMeasurable.ae_eq_mk
  have ht (i : J) : ∀ᵐ x ∂μ i, d i x ≠ 0 → t i x = u i x := by
    filter_upwards [hf i] with x hx hn
    funext v
    exact ite_eq_right (hx ▸ hn)
  refine of_rotating_series μ d t ?_ ?_ hd hs ?_
  · intro v j
    obtain ⟨M,hM⟩ := hb v j
    refine ⟨max ‖standardHeckeScalar (padicField v.val) p j‖ M,fun i => ⟨?_,?_⟩⟩
    · have hm' : Measurable (f i) := (hd i).aestronglyMeasurable.stronglyMeasurable_mk.measurable
      have h0 : MeasurableSet {x | f i x = 0} := hm' (measurableSet_singleton _)
      simp only [t, apply_ite (standardHeckeScalar (padicField v.val)), ite_apply]
      let a := standardHeckeScalar (padicField v.val) p j
      have h := (hm v j i).aemeasurable
      have hme : Measurable fun x => if f i x = 0 then a else h.mk _ x :=
        Measurable.ite h0 measurable_const h.measurable_mk
      apply hme.aestronglyMeasurable.congr
      filter_upwards [h.ae_eq_mk] with x hx
      simp only [← hx, a]
    · filter_upwards [hf i, hM i] with x hx hy
      unfold t
      split_ifs with h
      · exact le_max_left _ _
      · exact (hy (hx.symm ▸ h)).trans (le_max_right _ _)
  · intro i
    obtain ⟨b,L,hL,ha'⟩ := ha i
    refine ⟨b,L,hL,?_⟩
    filter_upwards [ht i,ha'] with x hx hy hn
    rw [hx hn]
    exact hy hn
  · intro l
    refine Eq.trans ?_ (he l)
    refine tsum_congr fun i => integral_congr_ae ?_
    filter_upwards [ht i] with x hx
    by_cases h : d i x = 0
    · simp [h]
    rw [hx h]

variable {H : ∀ i, E i → Type*} [∀ i x, NormedAddCommGroup (H i x)]
  [∀ i x, InnerProductSpace ℂ (H i x)] [∀ i x, CompleteSpace (H i x)]

/-- The empty-word trace suffices for absolute convergence. Neither the test
nor the intertwiner needs to commute with the Hecke operators. -/
theorem KPDiffuseWordExpansion.of_operator_series (μ : ∀ i, Measure (E i))
    [∀ i, (μ i).IsAddHaarMeasure]
    (A B : ∀ i x, H i x →L[ℂ] H i x) (Y : ∀ i x, Letter → H i x →L[ℂ] H i x)
    (u : ∀ i, E i → W → Eigenvalues (r+1))
    (hm : ∀ v : W, ∀ j : Fin (r+2), ∀ i,
      AEStronglyMeasurable (fun x => standardHeckeScalar (padicField v.val) (u i x v) j) (μ i))
    (hb : ∀ v : W, ∀ j : Fin (r+2), ∃ M : ℝ, ∀ i, ∀ᵐ x ∂μ i, ‖Y i x (v,j,false)‖ ≤ M)
    (hy : ∀ i, ∀ᵐ x ∂μ i, ∀ a y, Y i x a (A i x y) = heckeLetters (u i x) a • A i x y)
    (ha : ∀ i, KPRotatingRoot (μ i) (fun x => operatorTrace (B i x ∘L A i x)) (fun x => u i x w))
    (hc : ∀ i, ∀ᵐ x ∂μ i, IsTraceClass (B i x ∘L A i x))
    (hd : ∀ i, Integrable (fun x => operatorTrace (B i x ∘L A i x)) (μ i))
    (hs : Summable fun i => ∫ x, ‖operatorTrace (B i x ∘L A i x)‖ ∂μ i) :
    KPDiffuseWordExpansion V r w (fun l =>
      ∑' i, ∫ x, kpIntertwinedWordTrace (A i x) (B i x) (Y i x) l ∂μ i) := by
  refine of_supported_bounds μ (fun i x => operatorTrace (B i x ∘L A i x)) u hm ?_ ha hd hs ?_
  · intro v j
    obtain ⟨M,hM⟩ := hb v j
    refine ⟨M,fun i => ?_⟩
    filter_upwards [hy i,hM i] with x hx hx' hn
    exact (norm_le_of_intertwinedTrace_ne_zero _ _ hn (hx (v,j,false))).trans hx'
  · intro l
    refine tsum_congr fun i => integral_congr_ae ?_
    filter_upwards [hy i,hc i] with x hx hx'
    exact (kpIntertwinedWordTrace_eq _ _ _ hx' _ hx l).symm

end Series
end Langlands.KazhdanPatterson
