import Langlands.Endoscopy.LieGlobal.StableClasses
import Langlands.Stabilization.TwistedElliptic.StableIndex

/-! # The boundary of a geometric Lie transporter -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme Weighted.GeometricLie StableOrbit Stabilization.TwistedElliptic

universe u

/-- Rational classes in a geometric Lie orbit correspond to the kernel on
continuous Galois cohomology of the represented centralizer inclusion.
The formula specifies the correspondence for every transporter. -/
def LieBoundaryStatement : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k]
    {G T : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (X : Additive (lieKernel G k)) (i : T ⟶ G),
    (Lie.elementCentralizer G X.toMul).IsRepresentedBy i →
    ∃ e : LieClasses (AlgebraicClosure k) X ≃ GaloisH1.Kernel i,
      ∀ g : Transporter (Geom G) (extend (AlgebraicClosure k) G X),
        ∃ z : GaloisZ1 T, (e (rationalClass _ _ g)).val = Quotient.mk _ z ∧
          ∀ σ : Gal k, GaloisH1.onPoints i (z.val.val σ) = g.val⁻¹ * (σ • g.val)

end Langlands.Endoscopy.LieGlobal
