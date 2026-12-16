import Langlands.Ngo.GoodCharacteristic
import Langlands.Ngo.ToralTangent
import Langlands.GroupScheme.Reductive.Pinning

/-! # Lifting geometric quotient points to a standard position -/

universe u

open AlgebraicGeometry Langlands.GroupScheme

namespace Langlands.Ngo

/-- A geometric point of the toral quotient has a toral lift whose vanishing
roots are cut out by a rational functional in the closed dominant chamber. -/
def StandardToralLiftStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ a : toralInvariants k p.rootDatum →ₐ[k] k,
      ∃ (ξ : lieKernel p.torus.toGrp k) (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] k)
          (l : characterLattice p.torus →+ ℚ),
        IsToralTangent ξ x ∧ x.comp (toralInvariants k p.rootDatum).val = a ∧
        (∀ i ∈ p.base.support, 0 ≤ l (p.rootDatum.root i)) ∧
        ∀ i, x (toralLinear k (p.rootDatum.root i)) = 0 ↔ l (p.rootDatum.root i) = 0

end Langlands.Ngo

#check Langlands.Ngo.StandardToralLiftStatement
#print Langlands.Ngo.StandardToralLiftStatement
#print axioms Langlands.Ngo.StandardToralLiftStatement
