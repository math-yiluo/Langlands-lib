import Langlands.Ngo.LieRegular
import Langlands.Ngo.PrincipalBorel

/-! # Finiteness of the classical flags of a regular Lie element -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Local

/-- Over an algebraically closed field the flags containing a regular
element are covered by a finite list of cosets `g B`. -/
def RegularFlagFinitenessStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ X : Additive (lieKernel G k),
      Set.range (Lie.vectorPoints G k X).left ⊆ lieRegular p b →
      ∃ F : Set (Lie.AffinePoints G k), F.Finite ∧
        ∀ g : Lie.AffinePoints G k, adjoint G k g⁻¹ X ∈ principalBorelLie p →
          ∃ t ∈ F, t⁻¹ * g ∈ (SubgroupFunctor.range (principalBorelHom p)).carrier _

end Langlands.Ngo.Local

#check Langlands.Ngo.Local.RegularFlagFinitenessStatement
#print Langlands.Ngo.Local.RegularFlagFinitenessStatement
