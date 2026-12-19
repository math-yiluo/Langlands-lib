import Langlands.Endoscopy.Weighted.StableMeasure

/-! # From the unit facet comparison to normalized class sums -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LieSumData

open ActionOrbital MeasureTheory QuotientIntegration MulAction
open scoped NNReal

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (D : LieSumData F) (m : D.Measures)

/-- One summand before multiplication by the ordinary-class character. -/
def unitTerm (c : D.C) : ℂ :=
  weightedLieIntegral F D.G (D.point c) (m.ν c) D.μ (D.Y c) (unitTest D.U)

/-- The same orbit, in the normalization of the constant hyperspecial facet
function. The ambient measure is multiplied by `a` and the centralizer measure
by `h`. The real measure and height convention are fixed. -/
def facetTerm (a h : ℝ≥0) (c : D.C) : ℂ :=
  weightedLieIntegral F D.G (D.point c) ((a / h) • m.ν c) D.μ (D.Y c) (facetUnit a D.U)

theorem facetTerm_eq {a : ℝ≥0} (ha : 0 < a) (h : ℝ≥0) (c : D.C) :
    D.facetTerm m a h c = (h : ℂ)⁻¹ * D.unitTerm m c := by
  have hprod :
      arthurIntegrand D.μ (D.Y c) (orbitFunction D.G (D.point c) (facetUnit a D.U)) =
        fun x => ((a⁻¹ : ℝ≥0) : ℂ) *
          arthurIntegrand D.μ (D.Y c) (orbitFunction D.G (D.point c) (unitTest D.U)) x := by
    rw [orbitFunction_facetUnit]
    funext x
    exact mul_left_comm _ _ _
  unfold facetTerm unitTerm weightedLieIntegral arthurIntegral
  rw [hprod, integral_smul_nnreal_measure, integral_const_mul, NNReal.smul_def,
    Complex.real_smul, NNReal.coe_div, NNReal.coe_inv, Complex.ofReal_div, Complex.ofReal_inv]
  have hn : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [div_eq_mul_inv, mul_assoc (a : ℂ), mul_left_comm (h : ℂ)⁻¹, ← mul_assoc (a : ℂ),
    mul_inv_cancel₀ hn, one_mul, mul_left_comm]

/-- The ordinary-class input to the comparison at the hyperspecial facet.
`e` pairs representatives, and `h` gives the common ratio of the centralizer
measures for each pair. -/
def FacetComparison {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (E : LieSumData L) (n : E.Measures)
    (e : D.C ≃ E.C) (q count dim : ℕ) (h : D.C → ℝ≥0) : Prop :=
  0 < q ∧ 0 < count ∧ ∀ c, 0 < h c ∧
    D.facetTerm m (hyperspecialMass q count dim) (h c) c =
      E.facetTerm n (hyperspecialMass q count dim) (h c) (e c)

variable {D m} {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] {E : LieSumData L} {n : E.Measures}
  {e : D.C ≃ E.C} {q count dim : ℕ} {h : D.C → ℝ≥0}

theorem FacetComparison.unitTerm_eq (hc : D.FacetComparison m E n e q count dim h)
    (c : D.C) : D.unitTerm m c = E.unitTerm n (e c) := by
  have ha := hyperspecialMass_pos hc.1 hc.2.1 dim
  obtain ⟨hh, he⟩ := hc.2.2 c
  rw [D.facetTerm_eq m ha, E.facetTerm_eq n ha] at he
  exact mul_left_cancel₀ (inv_ne_zero (by exact_mod_cast hh.ne')) he

theorem FacetComparison.value_eq (hc : D.FacetComparison m E n e q count dim h)
    {w : D.C → ℂ} {w' : E.C → ℂ} (hw : ∀ c, w c = w' (e c)) :
    D.value m w = E.value n w' := by
  let := Fintype.ofFinite D.C
  let := Fintype.ofFinite E.C
  exact Fintype.sum_equiv e (fun c => w c * D.unitTerm m c)
    (fun c => w' c * E.unitTerm n c) (fun c => congrArg₂ _ (hw c) (hc.unitTerm_eq c))

theorem FacetComparison.trivial_eq (hc : D.FacetComparison m E n e q count dim h) :
    D.value m (fun _ => 1) = E.value n (fun _ => 1) :=
  hc.value_eq fun _ => rfl

/-- An orbital integral of the unit vanishes if no conjugate lies in the lattice. -/
theorem unitTerm_eq_zero (m : D.Measures) (c : D.C)
    (h : ∀ g : D.G, g • D.point c ∉ D.U) : D.unitTerm m c = 0 := by
  have hz : orbitFunction D.G (D.point c) (unitTest D.U) = fun _ => 0 := by
    funext x
    induction x using Quotient.inductionOn with
    | _ g => exact Set.indicator_of_notMem (h g⁻¹) (fun _ => (1 : ℂ))
  unfold unitTerm weightedLieIntegral arthurIntegral
  rw [hz]
  simp [arthurIntegrand]

theorem value_eq_zero (m : D.Measures) (w : D.C → ℂ)
    (h : ∀ c (g : D.G), g • D.point c ∉ D.U) : D.value m w = 0 := by
  let := Fintype.ofFinite D.C
  change ∑ c, w c * D.unitTerm m c = 0
  exact Finset.sum_eq_zero fun c _ => by rw [unitTerm_eq_zero m c (h c), mul_zero]

end Langlands.Endoscopy.Weighted.LieSumData
