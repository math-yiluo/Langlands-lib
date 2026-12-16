import Langlands.Ngo.PrincipalAction
import Langlands.GroupScheme.Reductive.SplitPinningBaseChange

/-! # Functoriality of the pinned sum, grading and principal triple -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo

/-- Transport by an isomorphism of split pinnings, in particular by any
pinning-preserving automorphism. -/
def PrincipalIsoStatement : Prop :=
  ∀ (k : Type u) [Field k] (G H : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] (p : SplitPinning G) (q : SplitPinning H)
    (i : SplitPinning.Iso p q),
    let L := Lie.targetMapLinear i.groupIso.hom (CommRingCat.of k)
    (GoodCharacteristic k p.base ↔ GoodCharacteristic k q.base) ∧
    L (principalPlus p) = principalPlus q ∧
    (principalCentralizer p).map L = principalCentralizer q ∧
    (∀ n : ℤ, (principalGrade p n).map L = principalGrade q n) ∧
    (GoodCharacteristic k p.base →
      L (principalH p) = principalH q ∧ L (principalMinus p) = principalMinus q)

/-- Compatibility for every base change of the split pinning. The tangent map is
`1 ⊗ x` followed by the actual comparison with the Lie algebra over the extension. -/
def PrincipalBaseChangeStatement : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K]
    (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffineHom G.X.hom] (p : SplitPinning G)
    (q : p.BaseChange K),
    let L := p.lieBaseChange K
    (GoodCharacteristic k p.base ↔ GoodCharacteristic K q.pinning.base) ∧
    (∀ x y, L ⁅x, y⁆ = ⁅L x, L y⁆) ∧
    L (principalPlus p) = principalPlus q.pinning ∧
    Submodule.span K (L '' (principalCentralizer p : Set _)) = principalCentralizer q.pinning ∧
    (∀ n : ℤ, Submodule.span K (L '' (principalGrade p n : Set _)) = principalGrade q.pinning n) ∧
    (GoodCharacteristic k p.base →
      L (principalH p) = principalH q.pinning ∧ L (principalMinus p) = principalMinus q.pinning)

end Langlands.Ngo
