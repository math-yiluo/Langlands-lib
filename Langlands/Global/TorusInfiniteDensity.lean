import Langlands.Global.AdelicTorusOpenImage

/-! # Density of the rational points of a torus at the archimedean places -/

namespace Langlands.Global

open _root_.AlgebraicGeometry GroupScheme

set_option autoImplicit false

/-- Real approximation for tori over a number field: the rational points of an affine torus `T`
over a number field `F` are dense in its points over the product `∏_{v | ∞} F_v` of the
archimedean completions. -/
def TorusInfiniteDensityStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine T.X.left], IsTorus T →
    DenseRange (fun d : RationalGroupPoints F T =>
      AdelicGroupPoints.infinite F T (AdelicGroupPoints.rational F T d))

end Langlands.Global
