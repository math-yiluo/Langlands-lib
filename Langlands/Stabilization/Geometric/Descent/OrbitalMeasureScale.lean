import Langlands.Stabilization.Geometric.Descent.NormalizedTransport
import Langlands.Analysis.Local.NormalSubgroupModularCharacter
import Langlands.Analysis.Local.QuotientCompatibleScaling

/-! # Comparison of measures on a single orbital quotient -/

noncomputable section

open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory
open scoped Classical NNReal CompactlySupported

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric.Descent

section Comparison

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (H : Subgroup G) (hH : IsClosed (H : Set G))
    [MeasurableSpace H] [BorelSpace H]
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (η : Measure H) [IsFiniteMeasureOnCompacts η] [η.IsMulRightInvariant] [η.IsOpenPosMeasure]

include hH η in
omit [SecondCountableTopology G] in
private theorem test_lift (φ : C_c(LeftQuotient H, ℝ)) :
    ∃ f : C_c(G, ℝ), ∀ (ν : Measure (LeftQuotient H)) [IsFiniteMeasureOnCompacts ν],
      (∫ x, f x ∂rightQuotientLift H hH η ν) = ∫ q, φ q ∂ν := by
  obtain ⟨f, hf, _⟩ := exists_positiveLifting_of_isMulRightInvariant H hH η φ
  have he : quotientAverageRealPositive H hH η f = φ := by
    ext q
    exact Quotient.inductionOn q hf
  exact ⟨f, fun ν _ => by rw [integral_rightQuotientLift, he]⟩

include hH η in
private theorem openPos_lift (ν : Measure (LeftQuotient H)) [ν.Regular] (hν : ν ≠ 0)
    (hi : ∀ g : G, MeasurePreserving (rightTranslate H g) ν ν) :
    (rightQuotientLift H hH η ν).IsOpenPosMeasure := by
  let := leftQuotient_t2Space H hH
  let := leftQuotient_locallyCompactSpace H
  let M := rightQuotientLift H hH η ν
  have hM : M ≠ 0 := by
    obtain ⟨φ, hφ⟩ := exists_compact_integral_ne_zero ν hν
    obtain ⟨f, hf⟩ := test_lift H hH η φ
    intro h
    apply hφ
    rw [← hf ν, show rightQuotientLift H hH η ν = 0 from h, integral_zero_measure]
  have : M.IsMulRightInvariant := rightQuotientLift_rightInvariant H hH η ν hi
  have : NeZero M.inv := ⟨by
    intro he
    apply hM
    rw [← Measure.inv_inv M, he]
    simp [Measure.inv_def]⟩
  have hp : M.inv.inv.IsOpenPosMeasure := inferInstance
  rwa [Measure.inv_inv] at hp

include hH η in
/-- Right invariant regular measures on a left quotient are proportional.
The subgroup measure is only required to be right invariant. -/
theorem quotient_smul (μ ν : Measure (LeftQuotient H)) [μ.Regular] [ν.Regular]
    (hm : μ ≠ 0) (hn : ν ≠ 0)
    (hi : ∀ g : G, MeasurePreserving (rightTranslate H g) μ μ)
    (hj : ∀ g : G, MeasurePreserving (rightTranslate H g) ν ν) :
    ∃ c : ℝ≥0, c ≠ 0 ∧ μ = c • ν := by
  let := leftQuotient_t2Space H hH
  let := leftQuotient_locallyCompactSpace H
  have := rightQuotientLift_rightInvariant H hH η μ hi
  have := rightQuotientLift_rightInvariant H hH η ν hj
  have := openPos_lift H hH η μ hm hi
  have := openPos_lift H hH η ν hn hj
  obtain ⟨c, hc, he⟩ := exists_eq_smul_of_isMulRightInvariant
    (rightQuotientLift H hH η ν) (rightQuotientLift H hH η μ)
  refine ⟨c, hc, Measure.ext_of_integral_eq_on_compactlySupported ?_⟩
  intro φ
  obtain ⟨f, hf⟩ := test_lift H hH η φ
  rw [← hf μ, he, integral_smul_nnreal_measure, hf ν, integral_smul_nnreal_measure]

end Comparison

section Orbit

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    {x : G} (m n : OrbitalLift.QuotientMeasure x)

private theorem exists_scale : ∃ c : ℝ≥0, c ≠ 0 ∧ m.ν = c • n.ν := by
  let H := twistedCentralizer (MonoidHom.id G) x
  have hH : IsClosed (H : Set G) := isClosed_twistedCentralizer _ continuous_id x
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  let := borel G
  have : BorelSpace G := ⟨rfl⟩
  let := borel H
  have : BorelSpace H := ⟨rfl⟩
  let := borel (LeftQuotient H)
  have : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  have := m.regular
  have := n.regular
  exact quotient_smul H hH (Measure.haar (G := H)).inv m.ν n.ν m.nonzero n.nonzero
    m.invariant n.invariant

/-- The positive scale of the first orbital measure with respect to the second. -/
def orbitalScale : ℝ≥0 := (exists_scale m n).choose

theorem orbitalScale_ne_zero : orbitalScale m n ≠ 0 := (exists_scale m n).choose_spec.1

theorem orbitalScale_spec : m.ν = orbitalScale m n • n.ν := (exists_scale m n).choose_spec.2

end Orbit

open scoped CategoryTheory.MonObj

attribute [local instance] GeometricTests.partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_locallyCompact
  GlobalCentralTorus.domain_secondCountable

variable {F : Type u} [Field F] [NumberField F] {H : GlobalKGroup F}
    {Z : GlobalCentralTorus H} {ζ : Z.Character} {S : Finset (Place F)}
    {T : GeometricTests ζ S} (D : DistributionBasis ζ S T) (k : H.Indices S)

theorem determinesMeasure : DeterminesMeasure D k := by
  intro y m n c r hm hn
  obtain ⟨f, hf⟩ : ∃ f : T.space, D.invariant (D.orbital c) f ≠ 0 := by
    by_contra! hz
    apply (D.A (D.orbital c).1).ne_zero (D.orbital c).2
    exact Subtype.ext (LinearMap.ext hz)
  have hval : OrbitalLift.value m f = (↑(orbitalScale m n) : ℂ) * OrbitalLift.value n f := by
    rw [LocalDescendant.orbitalLift_value_eq, LocalDescendant.orbitalLift_value_eq,
      orbitalScale_spec m n, integral_smul_nnreal_measure]
    rw [NNReal.smul_def, Complex.real_smul]
  rw [hm.value_eq, hn.value_eq] at hval
  have he : (↑(orbitalScale m n) : ℂ) = 1 :=
    mul_right_cancel₀ (mul_ne_zero r.ne_zero hf) (hval.symm.trans (one_mul _).symm)
  have hs : orbitalScale m n = 1 := by exact_mod_cast he
  have heq := orbitalScale_spec m n
  rw [hs, one_smul] at heq
  cases m
  cases n
  congr

end Langlands.Stabilization.Geometric.Descent
