import Langlands.Ngo.PartialPrincipalTorus
import Langlands.Ngo.GoodCharacteristic
import Mathlib.Topology.KrullDimension

/-! # A normal form for regular geometric Lie elements -/

universe u

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo

/-- A regular element is conjugate to the sum of a toral element and a
commuting partial sum of pinned simple root vectors. Regularity of the
representative is expressed by its scheme-theoretic centralizer. -/
def RegularCentralizerNormalFormStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ (X : lieKernel G k) {H : GroupScheme (Spec (CommRingCat.of k))} (i : H ⟶ G),
      (Lie.elementCentralizer G X).IsRepresentedBy i →
      topologicalKrullDim H.X.left = (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞) →
      ∃ (v : Lie.AffinePoints G k) (t : Additive (lieKernel G k)) (S : Finset p.base.support),
        t ∈ principalGrade p 0 ∧ ⁅t, partialPrincipalPlus p S⁆ = 0 ∧
        adjoint G k v (t + partialPrincipalPlus p S) = Additive.ofMul X ∧
        ∃ (H' : GroupScheme (Spec (CommRingCat.of k))) (i' : H' ⟶ G),
          (Lie.elementCentralizer G (t + partialPrincipalPlus p S).toMul).IsRepresentedBy i' ∧
          topologicalKrullDim H'.X.left =
            (Module.finrank ℤ (characterLattice p.torus) : WithBot ℕ∞)

end Langlands.Ngo

#check Langlands.Ngo.RegularCentralizerNormalFormStatement
#print Langlands.Ngo.RegularCentralizerNormalFormStatement
#print axioms Langlands.Ngo.RegularCentralizerNormalFormStatement
