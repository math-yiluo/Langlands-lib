import Langlands.GroupScheme.TorsorCartierPatch
import Langlands.GroupScheme.TorsorTwistPullback

/-! # Equivariant sections on torsor patches -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

namespace Langlands.GroupScheme.FppfTorsor

variable {S : Scheme.{u}} {G : GroupScheme S} {P Q R : FppfTorsor G}
  {Z : Over S} [ModObj G.X Z]

/-- Transport an equivariant map along a morphism of torsors. -/
def EquivariantMap.precomp (a : Q.EquivariantMap Z) (f : P ⟶ Q) : P.EquivariantMap Z where
  hom := f.iso.hom ≫ a.hom
  equivariant g p := by
    rw [← Category.assoc, f.equivariant, a.equivariant, Category.assoc]

@[simp] lemma EquivariantMap.precomp_id (a : P.EquivariantMap Z) :
    a.precomp (𝟙 P) = a :=
  EquivariantMap.ext (Category.id_comp a.hom)

lemma EquivariantMap.precomp_comp (a : R.EquivariantMap Z) (f : P ⟶ Q) (g : Q ⟶ R) :
    a.precomp (f ≫ g) = (a.precomp g).precomp f :=
  EquivariantMap.ext (Category.assoc f.iso.hom g.iso.hom a.hom)

attribute [local instance] TwistBaseChange.action

lemma EquivariantMap.pullback_precomp (a : Q.EquivariantMap Z) (f : P ⟶ Q)
    {T : Scheme.{u}} (b : T ⟶ S) :
    (a.precomp f).pullback b = (a.pullback b).precomp ((pullbackFunctor G b).map f) :=
  EquivariantMap.ext ((Over.pullback b).map_comp f.iso.hom a.hom)

@[reassoc] lemma EquivariantMap.pullback_fst (a : P.EquivariantMap Z)
    {T : Scheme.{u}} (b : T ⟶ S) :
    (a.pullback b).hom.left ≫ Limits.pullback.fst Z.hom b =
      Limits.pullback.fst P.X.hom b ≫ a.hom.left :=
  Limits.pullback.lift_fst _ _ _

variable {U D K : Over S} {i : K ⟶ U} {j : K ⟶ D}

namespace Patch

/-- Two equivariant maps to the base changes of `Z`. After identifying the
two restricted torsors via `A.e` their maps to `Z` agree. -/
@[ext] structure Section (A : Patch G i j) (Z : Over S) [ModObj G.X Z] where
  a : A.P.EquivariantMap ((Over.pullback U.hom).obj Z)
  b : A.Q.EquivariantMap ((Over.pullback D.hom).obj Z)
  comm : A.e.iso.hom.left ≫ projection G j A.Q ≫ b.hom.left ≫
    Limits.pullback.fst Z.hom D.hom =
    projection G i A.P ≫ a.hom.left ≫ Limits.pullback.fst Z.hom U.hom

variable {A B C : Patch G i j}

@[reassoc] lemma Hom.comm_left (v : A ⟶ B) :
    ((reindex G i).map v.f).iso.hom.left ≫ B.e.iso.hom.left =
      A.e.iso.hom.left ≫ ((reindex G j).map v.g).iso.hom.left :=
  congrArg (fun h => h.iso.hom.left) v.comm

/-- A compatible pair of arrows on the two pieces acts contravariantly on sections. -/
def Section.precomp (s : B.Section Z) (v : A ⟶ B) : A.Section Z where
  a := s.a.precomp v.f
  b := s.b.precomp v.g
  comm := by
    change A.e.iso.hom.left ≫ projection G j A.Q ≫ (v.g.iso.hom.left ≫ s.b.hom.left) ≫ _ =
      projection G i A.P ≫ (v.f.iso.hom.left ≫ s.a.hom.left) ≫ _
    rw [Category.assoc v.g.iso.hom.left, Category.assoc v.f.iso.hom.left,
      ← reindex_map_projection_assoc, ← reindex_map_projection_assoc,
      ← Hom.comm_left_assoc, s.comm]

@[simp] lemma Section.precomp_id (s : A.Section Z) : s.precomp (𝟙 A) = s :=
  Section.ext s.a.precomp_id s.b.precomp_id

lemma Section.precomp_comp (s : C.Section Z) (v : A ⟶ B) (w : B ⟶ C) :
    s.precomp (v ≫ w) = (s.precomp w).precomp v :=
  Section.ext (s.a.precomp_comp v.f w.f) (s.b.precomp_comp v.g w.g)

end Patch

variable (i j)

@[reassoc] lemma restrictPatch_e_fst (P : FppfTorsor G) :
    ((restrictPatch G i j).obj P).e.iso.hom.left ≫ projection G j (P.pullback D.hom) ≫
      Limits.pullback.fst P.X.hom D.hom =
    projection G i (P.pullback U.hom) ≫ Limits.pullback.fst P.X.hom U.hom := by
  change ((P.pullbackComparison U.hom i.left K.hom (Over.w i)).iso.hom.left ≫
    (P.pullbackComparison D.hom j.left K.hom (Over.w j)).iso.inv.left) ≫ _ = _
  unfold projection
  rw [Category.assoc, pullbackComparison_inv_fst, pullbackComparison_hom_fst]

/-- Restrict an equivariant map on a global torsor to a matching pair. -/
def EquivariantMap.restrictPatch (a : P.EquivariantMap Z) :
    ((FppfTorsor.restrictPatch G i j).obj P).Section Z where
  a := a.pullback U.hom
  b := a.pullback D.hom
  comm := by
    rw [pullback_fst, pullback_fst]
    exact restrictPatch_e_fst_assoc i j P a.hom.left

lemma EquivariantMap.restrictPatch_precomp (a : Q.EquivariantMap Z) (f : P ⟶ Q) :
    (a.precomp f).restrictPatch i j =
      (a.restrictPatch i j).precomp ((FppfTorsor.restrictPatch G i j).map f) :=
  Patch.Section.ext (a.pullback_precomp f U.hom) (a.pullback_precomp f D.hom)

/-- Unique gluing of equivariant maps on a fixed torsor along an effective Cartier divisor. -/
def CartierSectionStatement : Prop :=
  ∀ {S : Scheme.{u}} (G : GroupScheme S) [Flat G.X.hom] (P : FppfTorsor G)
    (Z : Over S) [ModObj G.X Z] [IsAffineHom Z.hom] (I : S.IdealSheafData)
    {U D K : Over S} (i : K ⟶ U) (j : K ⟶ D),
    IsCartierPatch I i j →
    Function.Bijective (fun a : P.EquivariantMap Z => a.restrictPatch i j)

end Langlands.GroupScheme.FppfTorsor
