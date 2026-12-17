import Langlands.Ngo.KostantSection
import Langlands.Ngo.ToralCentralizer

/-! # A regular toral orbit over a separably closed field -/

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.Ngo
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.Endoscopy.Weighted

/-- The unique point of the principal slice of the given characteristic is
already an adjoint translate of the toral point over the separably closed field. -/
def SeparableKostantStatement : Prop :=
  ∀ (k : Type u) [Field k] [IsSepClosed k]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ (ξ : lieKernel p.torus.toGrp k)
      (x : toralAlgebra k (characterLattice p.torus) →ₐ[k] k),
      IsToralTangent ξ x → IsUnit (x (rootDiscriminant k p.rootDatum).val) →
      ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
        ∃! Y : Additive (lieKernel G k), InKostantSlice p Y ∧
          Lie.vectorPoints G k (toralVector p ξ) ≫ χ = Lie.vectorPoints G k Y ≫ χ ∧
          ∃ g : Lie.AffinePoints G k, adjoint G k g (toralVector p ξ) = Y

end Langlands.Endoscopy.Weighted
