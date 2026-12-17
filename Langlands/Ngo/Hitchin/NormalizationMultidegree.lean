import Langlands.AlgebraicGeometry.SimultaneousNormalization
import Langlands.AlgebraicGeometry.SchemeFiberGeometry
import Langlands.AlgebraicGeometry.LocallyNoetherianComponentSchemes
import Langlands.AlgebraicGeometry.Picard.LineBundleInverse
import Langlands.Ngo.Hitchin.Curve
import Langlands.Ngo.Hitchin.LineComponents

/-! # Multidegrees on the components of a normalization -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Hitchin

/-- The coordinate indexed by `c` is the degree of the line pulled back
along the corresponding component of the normalization. -/
noncomputable def normalizationMultidegree {k : Type u} [Field k]
    (Y : Over (Spec (CommRingCat.of k))) {Z : Scheme.{u}} [IsLocallyNoetherian Z]
    (ξ : Z ⟶ Y.left) (L : LineBundle Y.left) (c : _root_.ConnectedComponents Z) : ℤ :=
  Curve.degree (Over.mk ((componentOpen Z c).ι ≫ ξ ≫ Y.hom))
    ((LineBundle.pullback ((componentOpen Z c).ι ≫ ξ)).obj L)

/-- Ngô §5.1, p. 90. Multidegree identifies the components of the Picard
stack of a reduced projective pure curve with the integer lattice indexed
by connected components of its normalization. -/
def NormalizationMultidegreeStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsAlgClosed k] (Y : Over (Spec (CommRingCat.of k)))
    [IsReduced Y.left] (_ : StacksIsProjective Y.hom)
    (_ : SchemeFiberGeometry.HasPureDimension Y.left 1)
    (Z : Scheme.{u}) [IsLocallyNoetherian Z] (ξ : Z ⟶ Y.left),
    IsCurveNormalization ξ →
    ∃ e : lineComponents Y ≃+ (_root_.ConnectedComponents Z → ℤ),
      ∀ L : LineBundle Y.left, e (lineClass Y L.classOf) = normalizationMultidegree Y ξ L

end Langlands.Ngo.Hitchin
