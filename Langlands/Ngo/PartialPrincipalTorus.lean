import Langlands.Ngo.PrincipalTriple
import Langlands.GroupScheme.Lie.ElementCentralizer

/-! # The torus stabilizer of a partial sum of pinned vectors -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

/-- The sum on a subset of the simple roots. At the full set this is `principalPlus`. -/
def partialPrincipalPlus {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (S : Finset p.base.support) :
    Additive (lieKernel G k) :=
  ∑ a ∈ S, p.pinning.rootVector a

/-- The character conditions imply fixation on every test scheme.
On field points they also follow from fixation. -/
def PartialPrincipalTorusStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) (S : Finset p.base.support),
    partialPrincipalPlus p S ∈ principalGrade p 1 ∧
    (∀ {U : Over (Spec (CommRingCat.of k))} (t : U ⟶ p.torus.toGrp.X),
      (∀ a ∈ S, t ≫ (CommGroupScheme.groupHom (p.rootDatum.root a)).hom.hom = 1) →
      t ≫ p.inclusion.hom.hom ∈ (Lie.elementCentralizer G (partialPrincipalPlus p S).toMul).carrier U) ∧
    (∀ t : Lie.AffinePoints p.torus.toGrp k,
      t ≫ p.inclusion.hom.hom ∈ (Lie.elementCentralizer G (partialPrincipalPlus p S).toMul).carrier _ →
      ∀ a ∈ S, t ≫ (CommGroupScheme.groupHom (p.rootDatum.root a)).hom.hom = 1)

end Langlands.Ngo

#check Langlands.Ngo.partialPrincipalPlus
#check Langlands.Ngo.PartialPrincipalTorusStatement
#print axioms Langlands.Ngo.PartialPrincipalTorusStatement
