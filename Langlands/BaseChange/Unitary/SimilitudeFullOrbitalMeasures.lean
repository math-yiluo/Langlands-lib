import Langlands.BaseChange.Unitary.SimilitudeGlobalTests

/-! # Reinstating the diagonal factor in adelic orbital integrals -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 1500000

open AlgebraicGeometry CategoryTheory MeasureTheory NumberField
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.PositiveRealTorus
open Langlands.GroupScheme Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.BaseChange.Unitary

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The diagonal factor can be included in the centralizer Haar measure,
using the same diagonal Haar in the integrand on the full group. -/
def SimilitudeFullOrbitalMeasures : Prop :=
  ∀ (k : Type) [Field k] [NumberField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (i : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (d : SimilitudeTraceNormalization k G i),
    let T := Gm (Spec (CommRingCat.of k))
    let A := intrinsicSubgroup k T
    let Z := positivePointMap k G T i
    let X := AdelicGroupPoints k G
    let Y := normOneSubgroup k G
    ∀ (Θ : X →* X) (θ : Y →* Y), Continuous Θ → Continuous θ →
      (∀ a, Θ (Z a) = Z a) → (∀ y : Y, (θ y).val = Θ y.val) →
      ∀ (m : SimilitudeLocalOrbitalMeasures θ Measure.haar) (x : Y),
      ∃ (E : A × twistedCentralizer θ x ≃ₜ* twistedCentralizer Θ x.val)
        (M : Measure (twistedCentralizer Θ x.val))
        (ν : Measure (LeftQuotient (twistedCentralizer Θ x.val))),
        (∀ p, (E p).val = Z p.1 * p.2.val.val) ∧
        M = Measure.map E ((similitudeDiagonalHaar k).prod (m.centralizer x)) ∧
        M.IsHaarMeasure ∧ ∃ h : M.IsMulRightInvariant, letI := h
        IsCompatible (twistedCentralizer Θ x.val) Measure.haar M ν ∧
        ∀ f : X → ℂ, m.value (similitudeCentralAverage k G i d f) x =
          twistedOrbitalIntegral Θ x.val ν (fun z => ∫ a, f (Z a * z) ∂similitudeDiagonalHaar k)

end Langlands.BaseChange.Unitary
