import Langlands.Stabilization.Descent.ParticularTorus
import Langlands.Stabilization.Descent.ParticularLiftComparison
import Langlands.Stabilization.Descent.DescentAmbientPin
import Langlands.Stabilization.Descent.NonstandardDefect

/-! # Pinned dual coordinates at the auxiliary occurrence of MW VII.9.7 -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4200
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.ParticularDual

open GroupScheme GeometricCoefficients DescentGeometry TwistedElliptic
open Global Endoscopy.Nonstandard Nonstandard

attribute [local instance] affine finiteType Endoscopy.MW.geometricAffine

universe r

/-- The particular model supplies block coordinates. When used at the
selected index they give one maximal datum for all presentations of the
selected parameter source and all stable bases of their geometric roots. -/
def OccurrenceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A B : Pinned F}
    {U : Ordinary.{r} A V} {W : Ordinary.{r} B V} (L : Nonstandard.Auxiliary U W),
    let X := (L.system.input L.index).X
    (∃ (h : Host X) (p : h.Pinning), p.Compatible) ∧
    ∀ (h : Host X) (p : h.Pinning), p.Compatible →
      (∃ S : Blocks p.d X.twist, S.coordinates.Normalizes ∧
        Models X.base.G X.base.twist S.coordinates) ∧
      (Uses X p.d →
        Aligned p.d X.twist h.a p.pinned ∧
        (∀ j, p.index ((Endoscopy.MW.pinnedTwist p.d X.twist).val.indexEquiv j) =
          ((p.index j).1, h.θ.indexEquiv (p.index j).2)) ∧
        (∀ (σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) j,
          p.index ((Endoscopy.LocalDuality.pinningStar p.d σ).val.indexEquiv j) =
            (σ.toAlgHom.comp (p.index j).1, (p.index j).2)) ∧
        ∃ C : Comparison X p.d,
          ∀ (R : ParticularLift.Framed X (L.parameters.data L.index).source) (Q : R.frame.T.Geom),
            (∃ b : Q.P.Base, StableBase R.frame Q b) ∧
            ∀ b : Q.P.Base, StableBase R.frame Q b →
              ∃ e : Alignment p R.model Q b, Nonempty (Torus C e))

end Langlands.Stabilization.Descent.ParticularDual
