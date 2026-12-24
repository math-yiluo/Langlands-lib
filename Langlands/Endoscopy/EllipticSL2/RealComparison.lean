import Langlands.Endoscopy.EllipticSL2.RealComparisonTests
import Langlands.Endoscopy.EllipticSL2.RealStability

/-! # Normalized real transfer on genuine and auxiliary test spaces -/

noncomputable section

open scoped MatrixGroups
open MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2

open RealSheets

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_compact sl2_locallyCompact

variable {d : ℝ} [Fact (¬ IsSquare d)] [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [MeasurableSpace (Torus d)] (a : ℝˣ) (μ : Measure (SL(2, ℝ))) [μ.IsHaarMeasure]
  (dt : Measure (Torus d)) (t : ℝˣ) {ρ : (Extension d)ˣ →* ℂˣ}
  (hρ : (fun y => (ρ y : ℂ)) ∈ smoothUnits d)

/-- Real transfer to smooth genuine functions on the elliptic root cover. -/
def realGenuineTransfer : groupTests →ₗ[ℂ] realGenuineTests d :=
  (realGenuineTestsEquiv d).toLinearMap.comp (realTransfer a μ dt t)

/-- Real transfer to smooth auxiliary tests with inverse central character `lambdaOne ρ`. -/
def realAuxiliaryTransfer (hρ : (fun y => (ρ y : ℂ)) ∈ smoothUnits d) :
    groupTests →ₗ[ℂ] realAuxiliaryTests ρ :=
  (realAuxiliaryTestsEquiv hρ).toLinearMap.comp (realTransfer a μ dt t)

variable (f : groupTests)

theorem realTransfer_comparison :
    realTestComparison hρ (realGenuineTransfer a μ dt t f) = realAuxiliaryTransfer a μ dt t hρ f :=
  realTestComparison_genuine hρ _

theorem realGenuineTransfer_eq_iff (G : realGenuineTests d) :
    realGenuineTransfer a μ dt t f = G ↔
      realTransfer a μ dt t f = (realGenuineTestsEquiv d).symm G :=
  (realGenuineTestsEquiv d).eq_symm_apply.symm

theorem realAuxiliaryTransfer_eq_iff (A : realAuxiliaryTests ρ) :
    realAuxiliaryTransfer a μ dt t hρ f = A ↔
      realTransfer a μ dt t f = (realAuxiliaryTestsEquiv hρ).symm A :=
  (realAuxiliaryTestsEquiv hρ).eq_symm_apply.symm

variable {u : ℝˣ} (hu : u ∉ normSubgroup d) {m : RegularMeasures d u}
  (h : ∀ z hz, CompatibleOrbits μ dt (m z hz))

include hu h in
theorem transfersRoot_iff_eq_realGenuineTransfer (G : realGenuineTests d) :
    TransfersRoot f.val AbsoluteValue.abs (realLambda a) t m G.val ↔
      G = realGenuineTransfer a μ dt t f := by
  obtain ⟨g,rfl⟩ := (realGenuineTestsEquiv d).surjective G
  change TransfersRoot _ _ _ _ _ (genuineEquiv (localStatement.2.1 d).1 g.val) ↔
    realGenuineTestsEquiv d g = realGenuineTestsEquiv d (realTransfer a μ dt t f)
  rw [(realGenuineTestsEquiv d).injective.eq_iff]
  exact transfersRoot_iff_eq_realTransfer a μ dt t hu h f g

include hu h in
theorem transfersAuxiliary_iff_eq_realAuxiliaryTransfer (A : realAuxiliaryTests ρ)
    (χ : (Extension d)ˣ →* ℂˣ) (θ : Torus d →* ℂˣ) (s : ℝˣ) (hχ : IsChi d χ)
    (hθ : ∀ x, rootParameter χ x * θ (hilbertMap d x) = 1) :
    TransfersAuxiliary f.val AbsoluteValue.abs (realLambda a) t ρ χ θ s m A.val ↔
      A = realAuxiliaryTransfer a μ dt t hρ f := by
  let e := realAuxiliaryTestsEquiv hρ
  obtain ⟨g,rfl⟩ := e.surjective A
  change TransfersAuxiliary _ _ _ _ _ _ _ _ _ (auxiliaryLift ρ g.val) ↔
    e g = e (realTransfer a μ dt t f)
  rw [e.injective.eq_iff, ← auxiliaryComparison_lift (localStatement.2.1 d).1]
  exact transfersAuxiliary_iff_eq_realTransfer a μ dt t hu h f g ρ χ θ s hχ hθ

variable [dt.IsHaarMeasure] (f₀ : groupTests)

omit [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))] [MeasurableSpace (Torus d)] in
theorem realGenuineTestsEquiv_symm_even_iff (G : realGenuineTests d) :
    (realGenuineTestsEquiv d).symm G ∈ realEvenTests d ↔ ∀ p, G.val.val p⁻¹ = G.val.val p := by
  rw [← realGenuineTestsEquiv_even_iff, LinearEquiv.apply_symm_apply]

omit [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))] [MeasurableSpace (Torus d)] in
theorem realAuxiliaryTestsEquiv_symm_even_iff (A : realAuxiliaryTests ρ) :
    (realAuxiliaryTestsEquiv hρ).symm A ∈ realEvenTests d ↔
      ∀ y, A.val.val y⁻¹ * (ρ y : ℂ) ^ 2 = A.val.val y := by
  rw [← realAuxiliaryTestsEquiv_even_iff hρ, LinearEquiv.apply_symm_apply]

theorem mem_range_realGenuineTransfer (G : realGenuineTests d) :
    G ∈ LinearMap.range (realGenuineTransfer a μ dt t) ↔
      ∀ p, G.val.val p⁻¹ = G.val.val p := by
  refine Iff.trans ?_ ((mem_range_realTransfer a μ dt t
    ((realGenuineTestsEquiv d).symm G)).trans (realGenuineTestsEquiv_symm_even_iff G))
  exact exists_congr fun x => realGenuineTransfer_eq_iff a μ dt t x G

theorem mem_range_realAuxiliaryTransfer (A : realAuxiliaryTests ρ) :
    A ∈ LinearMap.range (realAuxiliaryTransfer a μ dt t hρ) ↔
      ∀ y, A.val.val y⁻¹ * (ρ y : ℂ) ^ 2 = A.val.val y := by
  refine Iff.trans ?_ ((mem_range_realTransfer a μ dt t
    ((realAuxiliaryTestsEquiv hρ).symm A)).trans (realAuxiliaryTestsEquiv_symm_even_iff hρ A))
  exact exists_congr fun x => realAuxiliaryTransfer_eq_iff a μ dt t hρ x A

theorem exists_realGenuineTransfer_fixed_regular_iff (G : realGenuineTests d) :
    (∃ x, SameRealRegularIntegrals μ x f₀ ∧ realGenuineTransfer a μ dt t x = G) ↔
      ∀ p, G.val.val p⁻¹ = G.val.val p := by
  simp only [realGenuineTransfer_eq_iff]
  rw [exists_realTransfer_fixed_regular_iff]
  exact realGenuineTestsEquiv_symm_even_iff G

theorem exists_realAuxiliaryTransfer_fixed_regular_iff (A : realAuxiliaryTests ρ) :
    (∃ x, SameRealRegularIntegrals μ x f₀ ∧ realAuxiliaryTransfer a μ dt t hρ x = A) ↔
      ∀ y, A.val.val y⁻¹ * (ρ y : ℂ) ^ 2 = A.val.val y := by
  simp only [realAuxiliaryTransfer_eq_iff]
  rw [exists_realTransfer_fixed_regular_iff]
  exact realAuxiliaryTestsEquiv_symm_even_iff hρ A

end Langlands.Endoscopy.EllipticSL2
