import Langlands.Endoscopy.LieGlobal.AdelicPoisson
import Langlands.Stabilization.TwistedElliptic.ShaRelative

/-! # Rational multiplicities of adelic Lie classes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme Stabilization.TwistedElliptic

/-- Rational classes over an adelic orbit with a rational representative
of toral centralizer form a finite set parametrized by the relative Hasse
kernel for that representative. -/
def LieHasseStatement : Prop :=
  ∀ {k : Type} [Field k] [NumberField k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (X : Additive (lieKernel G k)) (a : AdelicClasses X)
      (c : LieClasses (AlgebraicClosure k) X), adelicClass X c = a →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G),
      IsTorus T.toGrp →
      (Lie.elementCentralizer G (classVector (AlgebraicClosure k) X c).toMul).IsRepresentedBy i →
      Finite (rationalFibre X a) ∧ Nonempty (rationalFibre X a ≃ ShaOne.Relative i) ∧
        Nonempty (rationalFibre X a ≃ NumberFieldHasseKernel.Relative (F := k) i)

end Langlands.Endoscopy.LieGlobal
