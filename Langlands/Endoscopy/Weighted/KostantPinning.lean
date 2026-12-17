import Langlands.Ngo.PrincipalAction
import Langlands.GroupScheme.Reductive.SplitRootRankOneRelations
import Langlands.GroupScheme.Reductive.AffineRootLieDerivative

/-! # Simple root coordinates adapted to the lowering element -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.Lie Langlands.GroupScheme.LocalSplitCell
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G) (c : p.base.support → ℤ)

/-- Simple coroot coordinates of the sum of the positive coroots. -/
def IsPrincipalExpansion : Prop :=
  ∑ a : p.base.support, c a • p.rootDatum.coroot a = Ngo.principalCocharacter p

local instance : IsAffineHom (Ga k).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1

/-- Opposite pairs linked by the rank-one relation. The positive tangent is
scaled to the given pinning by the corresponding integer coefficient. -/
structure KostantRootMaps where
  pos : p.base.support → (Ga k ⟶ G)
  neg : p.base.support → (Ga k ⟶ G)
  pos_weight (a : p.base.support) :
    VectorGroup.IsTorusEquivariant p.inclusion (pos a) (p.rootDatum.root a)
  neg_weight (a : p.base.support) :
    VectorGroup.IsTorusEquivariant p.inclusion (neg a) (-p.rootDatum.root a)
  relation (a : p.base.support) (Z : Over (Spec (CommRingCat.of k))) :
    RootCell.RelationOver p.inclusion (p.rootDatum.coroot a) (pos a) (neg a) Z
  tangent (a : p.base.support) :
    (c a : k) • targetMapLinear (pos a) k (gaEpsilon k) = p.pinning.rootVector a

/-- Under the principal grading bound, the rescaling is by units and the
negative simple sum for these root maps is the prescribed lowering element. -/
def KostantPinningStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), Ngo.GoodCharacteristic k p.base →
    (∃! c, IsPrincipalExpansion p c) ∧
      ∀ c, IsPrincipalExpansion p c →
        (∀ a, IsUnit (c a : k)) ∧ Nonempty (KostantRootMaps p c) ∧
          ∀ r : KostantRootMaps p c,
            ∑ a : p.base.support, targetMapLinear (r.neg a) k (gaEpsilon k) =
              Ngo.principalMinus p

end Langlands.Endoscopy.Weighted
