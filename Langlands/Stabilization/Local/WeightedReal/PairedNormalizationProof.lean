import Langlands.Stabilization.Local.WeightedReal.PairedNormalization

/-! # Proof of comparison with the ordinary µ normalization -/

noncomputable section

open Filter Langlands.GMFamily Langlands.TraceFormula.Ordinary.WeightedCharacter
open TraceChambers OperatorNormalization
open scoped Classical Topology ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w

namespace PairedNormalization

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} {A : Finset E} {r s : E → ℂ → ℂ}
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {K : Finset E → Type w} [∀ S, NormedAddCommGroup (K S)] [∀ S, InnerProductSpace ℂ (K S)]
    (N : ∀ S, StrongDual ℝ a → H ≃ₗᵢ[ℂ] K S) {x : StrongDual ℝ a}

private theorem root_ne (h : ∀ α ∈ A, r α (axis (x (restrictedRoot a α))) ≠ 0)
    (S : Finset E) : rootProduct a A r x S 0 ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro α hα
  split
  · simpa [onRootLine] using h α hα
  · exact one_ne_zero

private theorem root_analytic (h : ∀ α ∈ A, AnalyticAt ℂ (r α) (axis (x (restrictedRoot a α))))
    (S : Finset E) : AnalyticAt ℝ (rootProduct a A r x S) 0 := by
  let f := fun α (Λ : StrongDual ℝ a) =>
    if α ∈ S then onRootLine a r x α (Λ (restrictedRoot a α)) else 1
  have he : rootProduct a A r x S = ∏ α ∈ A, f α := by
    ext Λ
    simp only [Finset.prod_apply, f, rootProduct]
  rw [he]
  apply Finset.analyticAt_prod
  intro α hα
  by_cases hS : α ∈ S
  · simp only [f, ite_eq_left hS]
    let v := restrictedRoot a α
    let g := fun Λ : StrongDual ℝ a => axis (x v + Λ v)
    let ev : StrongDual ℝ a →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
    have hl : AnalyticAt ℝ (fun Λ : StrongDual ℝ a => Λ v) 0 := by
      have hEv := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := StrongDual ℝ a)
        (F := ℝ) ev (0 : StrongDual ℝ a)
      exact hEv
    have hh : AnalyticAt ℝ (fun Λ : StrongDual ℝ a => x v + Λ v) 0 :=
      (analyticAt_const (v := x v)).add hl
    have hg : AnalyticAt ℝ g 0 :=
      ((Complex.ofRealCLM.analyticAt _).comp hh).mul (analyticAt_const (v := Complex.I))
    have hr : AnalyticAt ℝ (r α) (g 0) := by
      simpa [g, v] using (h α hα).restrictScalars (𝕜 := ℝ)
    exact hr.comp hg
  · simp only [f, ite_eq_right hS]
    exact analyticAt_const

private theorem root_wall (r : E → ℂ → ℂ) (hA : A ⊆ R) {S T : Finset E} {v : a}
    (hw : IsAdjacentAlong R a S T v) (Λ : StrongDual ℝ a) (hΛ : Λ v = 0)
    (hS : rootProduct a A r x S 0 ≠ 0) :
    rootProduct a A r x T Λ =
      rootProduct a A r x T 0 / rootProduct a A r x S 0 * rootProduct a A r x S Λ := by
  rw [div_mul_eq_mul_div, eq_div_iff hS]
  unfold rootProduct
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro α hα
  by_cases ha : ∃ t : ℝ, restrictedRoot a α = t • v
  · obtain ⟨t, ht⟩ := ha
    simp only [ht, map_smul, hΛ, smul_zero, zero_apply]
  · have hi := hw.2.2 α (hA hα) (not_exists.mp ha)
    simp only [hi, mul_comm]

private theorem pair_product (A : Finset E) (r s : E → ℂ → ℂ) (x : StrongDual ℝ a)
    (S : Finset E) (Λ : StrongDual ℝ a) :
    RegularWeight.product a (forward a A r N x) (backward a A s N x) S Λ =
      algebraMap ℂ (H →L[ℂ] H) (rootProduct a A r x S Λ * rootProduct a A s x S Λ) := by
  ext y
  simp [RegularWeight.product, forward, backward, Algebra.algebraMap_eq_smul_one, smul_smul]

private def scaled {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℂ U]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (e : U ≃ₗᵢ[ℂ] V) (c : ℂ) (hc : c ≠ 0) :
    U ≃L[ℂ] V :=
  ContinuousLinearEquiv.equivOfInverse (c • e.toLinearIsometry.toContinuousLinearMap)
    (c⁻¹ • e.symm.toLinearIsometry.toContinuousLinearMap)
    (fun y => by simp [smul_inv_smul₀ hc]) (fun y => by simp [inv_smul_smul₀ hc])

private theorem unitary_wall (hN : RankOneTransitions R a N) {S T : Finset E}
    (hS : S ∈ parabolics R a) (hT : T ∈ parabolics R a) {v : a} (hw : IsAdjacentAlong R a S T v)
    (x Λ : StrongDual ℝ a) (hΛ : Λ v = 0) (y : H) :
    ((N S x).symm.trans (N T x)) (N S (x + Λ) y) = N T (x + Λ) y := by
  have he := congrArg LinearIsometryEquiv.symm
    (hN S hS T hT v hw x (x + Λ) (by simp [hΛ]))
  change (N S x).symm.trans (N T x) = (N S (x + Λ)).symm.trans (N T (x + Λ)) at he
  rw [he]
  simp

private theorem regular_data [FiniteDimensional ℂ H] (hA : A ⊆ R) (hN : RankOneTransitions R a N)
    (hx : x ∈ regularAxis a A r s)
    (han : ∀ S ∈ parabolics R a,
      AnalyticAt ℝ (fun Λ => (N S (x + Λ)).toLinearIsometry.toContinuousLinearMap) 0 ∧
      AnalyticAt ℝ (fun Λ => (N S (x + Λ)).symm.toLinearIsometry.toContinuousLinearMap) 0) :
    RegularWeight.RegularData R a (forward a A r N x) (backward a A s N x) := by
  have hr := root_ne (a := a) (r := r) (A := A) (x := x) (fun α h => (hx α h).2.2.1)
  have hs := root_ne (a := a) (r := s) (A := A) (x := x) (fun α h => (hx α h).2.2.2)
  constructor
  · intro S _
    rw [pair_product]
    exact ⟨⟨scaled (N S (x + 0)) _ (hr S), rfl⟩,
      (isUnit_iff_ne_zero.mpr (mul_ne_zero (hr S) (hs S))).map _⟩
  · rw [eventually_all_finset]
    intro S hS
    let _ : FiniteDimensional ℂ (K S) := (N S x).toLinearEquiv.finiteDimensional
    let _ := FiniteDimensional.complete ℂ H
    let _ := FiniteDimensional.complete ℂ (K S)
    have h1 : AnalyticAt ℝ (forward a A r N x S) 0 :=
      (root_analytic (r := r) (x := x) (A := A) (fun α h => (hx α h).1) S).smul (han S hS).1
    have h2 : AnalyticAt ℝ (backward a A s N x S) 0 :=
      (root_analytic (r := s) (x := x) (A := A) (fun α h => (hx α h).2.1) S).smul (han S hS).2
    filter_upwards [h1.eventually_analyticAt, h2.eventually_analyticAt] with Λ h h'
    exact ⟨h.contDiffAt, h'.contDiffAt⟩
  · refine ⟨Set.univ, Filter.univ_mem, ?_⟩
    intro S hS T hT v hw
    let cr := rootProduct a A r x T 0 / rootProduct a A r x S 0
    let cs := rootProduct a A s x T 0 / rootProduct a A s x S 0
    have hcr : cr ≠ 0 := div_ne_zero (hr T) (hr S)
    have hcs : cs ≠ 0 := div_ne_zero (hs T) (hs S)
    refine ⟨scaled ((N S x).symm.trans (N T x)) cr hcr,
      Units.map (algebraMap ℂ (H →L[ℂ] H)) (Units.mk0 (cr * cs) (mul_ne_zero hcr hcs)), ?_⟩
    intro Λ _ hΛ
    constructor
    · ext y
      change rootProduct a A r x T Λ • N T (x + Λ) y =
        cr • ((N S x).symm.trans (N T x)) (rootProduct a A r x S Λ • N S (x + Λ) y)
      rw [map_smul, unitary_wall N hN hS hT hw x Λ hΛ, root_wall r hA hw Λ hΛ (hr S), smul_smul]
    · rw [pair_product, pair_product]
      change _ = _ * algebraMap ℂ (H →L[ℂ] H) (cr * cs)
      rw [← map_mul, root_wall r hA hw Λ hΛ (hr S), root_wall s hA hw Λ hΛ (hs S)]
      congr 1
      dsimp [cr, cs]
      ring

private theorem factors (A : Finset E) (r s : E → ℂ → ℂ) (x : StrongDual ℝ a)
    (S : Finset E) (Λ : StrongDual ℝ a) :
    regularMuFamily a A r s (fun _ _ _ => 1) x S Λ =
      ((rootProduct a A r x S 0 * rootProduct a A s x S 0) *
       (rootProduct a A r x S ((2 : ℝ)⁻¹ • Λ) * rootProduct a A s x S ((2 : ℝ)⁻¹ • Λ))⁻¹) *
       ((rootProduct a A r x S 0)⁻¹ * rootProduct a A r x S Λ) := by
  simp only [regularMuFamily, muNormalize, correct, relShift, inv_inv, mul_one, rootProduct,
    ← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl
  intro α _
  by_cases h : α ∈ S
  · simp [h, div_eq_mul_inv, mul_comm]
  · simp [h]

private theorem chamber_eq (hx : x ∈ regularAxis a A r s) :
    RegularWeight.chamber a (forward a A r N x) (backward a A s N x) =
      regularBlock a A r s N x 1 1 := by
  funext S Λ
  have hr := root_ne (a := a) (r := r) (A := A) (x := x) (fun α h => (hx α h).2.2.1) S
  have hi : (forward a A r N x S 0).inverse = (rootProduct a A r x S 0)⁻¹ •
      (N S x).symm.toLinearIsometry.toContinuousLinearMap := by
    apply ContinuousLinearMap.inverse_eq
    · ext y
      simp [forward, inv_smul_smul₀ hr]
    · ext y
      simp [forward, smul_inv_smul₀ hr]
  rw [RegularWeight.chamber, pair_product, pair_product, hi,
    ← map_inv_eq_ringInverse_map, ← map_mul, regularBlock, factors]
  ext y
  simp [Algebra.algebraMap_eq_smul_one, forward, block, shift, smul_smul, mul_comm, mul_assoc,
    mul_left_comm]

end PairedNormalization

open PairedNormalization

/-- Restoring the two normalizing factors yields the ordinary µ chamber and its weight. -/
theorem pairedNormalization : PairedNormalizationStatement.{u,v,w} := by
  intro E _ _ _ R a A hA r s H _ _ _ K _ _ N hN x hx han
  have he := chamber_eq N hx
  refine ⟨regular_data N hA hN hx han, he, ?_⟩
  rw [RegularWeight.weight, he]
  rfl

end Langlands.Stabilization.Local.WeightedReal
