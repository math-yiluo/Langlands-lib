import Langlands.Endoscopy.LieGlobal.ParabolicEigenvalue
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Rational.SplitTorus

/-! # Spectrum of an anisotropic torus acting on Lie coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme

universe u

/-- It suffices that the action of the centralizer on the ambient Lie
algebra factor through an anisotropic torus. The centralizer itself may
contain a split central torus. -/
def TorusSpectrumStatement : Prop :=
  ∀ {k : Type u} [Field k] [CharZero k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {n : ℕ}
    (c : Lie.FiniteCoordinates G n) (X : Additive (lieKernel G k))
    {C : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom C.X.hom] (i : C ⟶ G),
    (Lie.elementCentralizer G X.toMul).IsRepresentedBy i →
    ∀ {A : CommGroupScheme (Spec (CommRingCat.of k))} [IsAffineHom A.toGrp.X.hom],
    IsTorus A.toGrp → IsAnisotropic A.toGrp →
    ∀ (q : C ⟶ A.toGrp) (ρ : MatrixRepresentation A.toGrp (Fin n)),
      (Lie.adjointRepresentation c).restrict i = ρ.restrict q → HasEllipticSpectrum X

end Langlands.Endoscopy.LieGlobal
