import Langlands.Ngo.PrincipalTriple
import Langlands.Ngo.ChevalleyRestriction

/-! # Dilation of a homogeneous summand in a Lie element -/

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo

/-- The grading torus can scale a homogeneous summand of nonzero degree
arbitrarily while fixing a toral summand. The characteristic is the
same as that of the toral summand alone. -/
def PrincipalToralInvariantsStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (t : Additive (lieKernel G k)), t ∈ principalGrade p 0 →
    ∀ n : ℤ, n ≠ 0 → ∀ v ∈ principalGrade p n,
      (∀ c : k, c ≠ 0 → ∃ g : Lie.AffinePoints G k,
        adjoint G k g t = t ∧ adjoint G k g v = c • v) ∧
      ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
        Lie.vectorPoints G k (t + v) ≫ χ = Lie.vectorPoints G k t ≫ χ

end Langlands.Ngo

#check Langlands.Ngo.PrincipalToralInvariantsStatement
#print Langlands.Ngo.PrincipalToralInvariantsStatement
#print axioms Langlands.Ngo.PrincipalToralInvariantsStatement
