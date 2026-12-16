import Langlands.GroupScheme.Lie.VectorScheme
import Langlands.GroupScheme.Lie.BaseChange
import Langlands.GroupScheme.Lie.ElementCentralizer
import Langlands.GroupScheme.StabilizerTransport
import Langlands.GroupScheme.SchemeActionDominantOrbit
import Langlands.GroupScheme.Reductive.Semisimple

/-! # The adjoint stabilizer of a Lie element -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.GroupScheme.Lie
open ActionStabilizer

/-- Central points act trivially. Over a coefficient algebra the stabilizer fibre
represents the Lie-element centralizer and its affine points satisfy the adjoint
equation with the original group's coefficients. -/
def AdjointElementStabilizerStatement : Prop :=
  ∀ {k : Type u} [CommRing k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (b : SchemeAction G (vectorScheme G)),
    (∀ (A : Type u) [CommRing A] [Algebra k A] (g : AffinePoints G A)
      (v : Additive (lieKernel G A)),
      b.act g (vectorPoints G A v) = vectorPoints G A (adjoint G A g v)) →
    center G ≤ b.kernel ∧
    ∀ (K : Type u) [CommRing K] [Algebra k K] (X : lieKernel G K),
      let x := vectorPoints G K (Additive.ofMul X)
      let H := (GroupScheme.baseChange (algebraBaseMap k K)).obj G
      let Y := (kernelBaseChangeEquiv k K G K).symm X
      (elementCentralizer H Y).IsRepresentedBy (fibreInclusion b x) ∧
      ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra K A] [IsScalarTower k K A]
        (g : AffinePoints H A),
        let v := lieKernelMapLinear G (IsScalarTower.toAlgHom k K A) (Additive.ofMul X)
        g ∈ (SubgroupFunctor.range (fibreInclusion b x)).carrier
            ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K A))) ↔
          adjoint G A (affineBaseChangeEquiv k K G A g) v = v

end Langlands.GroupScheme.Lie
