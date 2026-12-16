import Langlands.AlgebraicGeometry.EtaleRelationQuotient
import Langlands.Geometry.EtaleDirectImage

/-!
# Change of base for a sheaf of quotients by varying relations

Use the universal property against direct images to identify the inverse
image, in particular along the immersion of a stratum in Ngô §5.5.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.Geometry.EtaleDirectImage Langlands.Shimura.Coefficients

universe u

namespace Langlands.AlgebraicGeometry.EtaleRelationQuotient

variable {X Y : Scheme.{u}} {M : Type u} [AddCommGroup M]

/-- Image of a constant representative over one étale object. -/
def sections {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (q : (constantSheaf X.smallEtaleTopology _).obj (AddCommGrpCat.of M) ⟶ F)
    (U : X.Etale) : AddCommGrpCat.of M ⟶ F.obj.obj (op U) :=
  (toSheafify X.smallEtaleTopology
    ((Functor.const X.Etaleᵒᵖ).obj (AddCommGrpCat.of M))).app (op U) ≫ q.hom.app (op U)

/-- `r` exhibits `T` as the inverse image of `F`, compatibly with `q`
on constant representatives. The universal arrow is written in terms of
the geometric direct image along `f`. -/
def IsInverseImage (f : Y ⟶ X)
    {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    {T : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    (q : (constantSheaf X.smallEtaleTopology _).obj (AddCommGrpCat.of M) ⟶ F)
    (r : (constantSheaf Y.smallEtaleTopology _).obj (AddCommGrpCat.of M) ⟶ T) : Prop :=
  ∃ η : F ⟶ (directImage f AddCommGrpCat.{u}).obj T,
    (∀ U : X.Etale, sections q U ≫ η.hom.app (op U) =
      sections r ((etaleObjectPullback f).obj U)) ∧
    ∀ (H : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u})
      (a : F ⟶ (directImage f AddCommGrpCat.{u}).obj H),
      ∃! b : T ⟶ H, η ≫ (directImage f AddCommGrpCat.{u}).map b = a

/-- The constant projection to the quotient by `A`. -/
def constantProjection (Y : Scheme.{u}) (A : AddSubgroup M) :
    (constantSheaf Y.smallEtaleTopology _).obj (AddCommGrpCat.of M) ⟶
      (constantSheaf Y.smallEtaleTopology _).obj (AddCommGrpCat.of (M ⧸ A)) :=
  (constantSheaf Y.smallEtaleTopology _).map (AddCommGrpCat.ofHom (QuotientAddGroup.mk' A))

end Langlands.AlgebraicGeometry.EtaleRelationQuotient

namespace Langlands.AlgebraicGeometry

open EtaleRelationQuotient

/-- The quotient pulls back to the quotient by the pulled-back relations.
On any locus of constant relations it pulls back to a constant sheaf. -/
def EtaleRelationBaseChangeStatement : Prop :=
  ∀ (X Y : Scheme.{u}) (f : Y ⟶ X) (M : Type u) [AddCommGroup M]
    (N : X → AddSubgroup M), OpenRelations N →
    IsInverseImage f (projection N) (projection (N ∘ f)) ∧
    ∀ A : AddSubgroup M, (∀ y : Y, N (f y) = A) →
      IsInverseImage f (projection N) (constantProjection Y A)

end Langlands.AlgebraicGeometry
