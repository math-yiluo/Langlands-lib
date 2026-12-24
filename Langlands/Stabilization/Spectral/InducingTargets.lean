import Langlands.Stabilization.Spectral.InducingSources
import Langlands.Stabilization.Spectral.LeviHeightAction
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducingTransport

/-! # Inducing targets for twisted normalizer elements -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

/-- Each twisted rational normalizer element gives an inducing target for the same
Levi, a compatible transport and the conjugate radical. -/
def InducingTargetsStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom], HasCommonIwasawa D →
    ∀ (X : InducingParabolic D M) {θ : AdelicGroupPoints F G ≃* AdelicGroupPoints F G},
      LeviHeight.IsGeometricTwist θ →
      ∀ d ∈ twistedNormalizer (AdelicGroupPoints.rationalSubgroup F G)
        (parabolicLeviRationalImage F X.p X.l) θ,
      ∃ Y : InducingParabolic D M, Nonempty (X.Transport Y (adjoint θ d)) ∧
        parabolicUnipotentImage F Y.p Y.iU =
          (parabolicUnipotentImage F X.p X.iU).map (adjoint θ d).toMonoidHom

end Langlands.Stabilization.Spectral
