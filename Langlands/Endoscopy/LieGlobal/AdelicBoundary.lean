import Langlands.Endoscopy.LieGlobal.AdelicPoisson
import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawa

/-! # Adelically trivial Lie transporter classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme Weighted.GeometricLie Stabilization.TwistedElliptic

universe u

/-- A geometric transporter between two rational Lie vectors can be
replaced by an adelic one precisely when its class in the cohomology
of the centralizer becomes trivial over the geometric adeles. -/
def AdelicBoundaryStatement : Prop :=
  ∀ {k : Type u} [Field k] [NumberField k]
    {G T : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    (X Y : Additive (lieKernel G k)) (i : T ⟶ G),
    (Lie.elementCentralizer G X.toMul).IsRepresentedBy i →
    ∀ (g : Geom G) (z : GaloisZ1 T),
      g • (extend (AlgebraicClosure k) G X).val = (extend (AlgebraicClosure k) G Y).val →
      (∀ σ : Gal k, GaloisH1.onPoints i (z.val.val σ) = g⁻¹ * (σ • g)) →
      ((adelicLieOrbits G).r X Y ↔ IsLocallyTrivial (Quotient.mk _ z : GaloisH1 T))

end Langlands.Endoscopy.LieGlobal
