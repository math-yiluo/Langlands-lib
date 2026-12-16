import Langlands.GroupScheme.TorsorTwistMap

/-! # Arbitrary base change for twists and descended sections -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open CategoryTheory.Functor Langlands.MonoidalActionMap
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.GroupScheme.FppfTorsor

variable {S T : Scheme.{u}} {H G : GroupScheme S}
  {P : FppfTorsor H} {R : FppfTorsor G}

namespace TwistBaseChange

variable (b : T ⟶ S) {X Y Z : Over S} {W : Over T}

/-- Evaluate a point over a changed base on the composite test scheme. -/
abbrev point (X : Over S) (W : Over T) :
    (W ⟶ (Over.pullback b).obj X) ≃ ((Over.map b).obj W ⟶ X) :=
  ((Over.mapPullbackAdj b).homEquiv W X).symm

lemma point_map (a : X ⟶ Y) (x : W ⟶ (Over.pullback b).obj X) :
    point b Y W (x ≫ (Over.pullback b).map a) = point b X W x ≫ a :=
  (Over.mapPullbackAdj b).homEquiv_naturality_right_symm _ _

/-- Pullback of a map out of a fibre product with the product comparison included. -/
abbrev binary (a : X ⊗ Y ⟶ Z) :
    (Over.pullback b).obj X ⊗ (Over.pullback b).obj Y ⟶ (Over.pullback b).obj Z :=
  LaxMonoidal.μ (Over.pullback b) X Y ≫ (Over.pullback b).map a

lemma point_binary (a : X ⊗ Y ⟶ Z) (x : W ⟶ (Over.pullback b).obj X)
    (y : W ⟶ (Over.pullback b).obj Y) :
    point b Z W (lift x y ≫ binary b a) =
      lift (point b X W x) (point b Y W y) ≫ a := by
  unfold binary
  rw [← Category.assoc, point_map]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [← point_map, Category.assoc, Monoidal.μ_fst, lift_fst, lift_fst]
  · rw [← point_map, Category.assoc, Monoidal.μ_snd, lift_snd, lift_snd]

/-- Pull back an auxiliary action, including when the acted-on scheme is a torsor
under another group. -/
abbrev action (H : GroupScheme S) (X : Over S) [ModObj H.X X] :
    ModObj ((baseChange b).obj H).X ((Over.pullback b).obj X) :=
  mappedModObj (Over.pullback b) H.X X

lemma point_smul (H : GroupScheme S) (X : Over S) [ModObj H.X X]
    (h : W ⟶ ((baseChange b).obj H).X) (x : W ⟶ (Over.pullback b).obj X) :
    letI := action b H X
    point b X W (h • x) = point b H.X W h • point b X W x :=
  point_binary b γ[H.X, X] h x

lemma isIso_pair (a : X ⊗ Y ⟶ Z) (ha : IsIso (lift (fst X Y) a)) :
    IsIso (lift (fst ((Over.pullback b).obj X) ((Over.pullback b).obj Y)) (binary b a)) := by
  let F := Over.pullback b
  let e := lift (fst (F.obj X) (F.obj Y)) (binary b a)
  have eq : e ≫ LaxMonoidal.μ F X Z = LaxMonoidal.μ F X Y ≫ F.map (lift (fst X Y) a) := by
    change lift (fst (F.obj X) (F.obj Y)) (LaxMonoidal.μ F X Y ≫ F.map a) ≫ _ = _
    rw [← Monoidal.μ_fst F X Y, ← comp_lift, Category.assoc, Monoidal.lift_μ]
  have : IsIso (e ≫ LaxMonoidal.μ F X Z) := by rw [eq]; infer_instance
  exact IsIso.of_isIso_comp_right e (LaxMonoidal.μ F X Z)

end TwistBaseChange

open TwistBaseChange

variable {V : Over S} [ModObj G.X V]

/-- Restriction of an equivariant map, with the pulled-back target action. -/
def EquivariantMap.pullback (a : R.EquivariantMap V) (b : T ⟶ S) :
    letI := TwistBaseChange.action b G V
    (R.pullback b).EquivariantMap ((Over.pullback b).obj V) := by
  letI := TwistBaseChange.action b G V
  refine ⟨(Over.pullback b).map a.hom, ?_⟩
  intro W g r
  apply (point b V W).injective
  erw [point_map b a.hom, point_smul b G R.X, a.equivariant, point_smul b G V,
    point_map b a.hom]

namespace TwistedTorsor

variable [ModObj H.X R.X] (D : TwistedTorsor P R)

lemma pullback_invariant (b : T ⟶ S) {W : Over T} (h : W ⟶ ((baseChange b).obj H).X)
    (p : W ⟶ (Over.pullback b).obj P.X) (r : W ⟶ (Over.pullback b).obj R.X) :
    letI := TwistBaseChange.action b H P.X
    letI := TwistBaseChange.action b H R.X
    lift (h • p) (h • r) ≫ binary b D.q = lift p r ≫ binary b D.q := by
  apply (point b D.Q.X W).injective
  rw [point_binary, point_binary, point_smul b H P.X, point_smul b H R.X, D.invariant]

lemma pullback_equivariant (b : T ⟶ S) {W : Over T} (g : W ⟶ ((baseChange b).obj G).X)
    (p : W ⟶ (Over.pullback b).obj P.X) (r : W ⟶ (Over.pullback b).obj R.X) :
    letI := TwistBaseChange.action b G R.X
    letI := TwistBaseChange.action b G D.Q.X
    lift p (g • r) ≫ binary b D.q = g • (lift p r ≫ binary b D.q) := by
  apply (point b D.Q.X W).injective
  rw [point_binary, point_smul b G R.X, D.equivariant, point_smul b G D.Q.X, point_binary]

/-- The twist of the two pulled-back torsors, with the pullback of the original
quotient torsor as its output. -/
def pullback (b : T ⟶ S) :
    letI : ModObj ((baseChange b).obj H).X (R.pullback b).X := TwistBaseChange.action b H R.X
    TwistedTorsor (P.pullback b) (R.pullback b) := by
  letI : ModObj ((baseChange b).obj H).X (R.pullback b).X := TwistBaseChange.action b H R.X
  exact ⟨D.Q.pullback b, binary b D.q, D.pullback_invariant b,
    TwistBaseChange.isIso_pair b D.q D.isIso_pair, D.pullback_equivariant b⟩

lemma pullback_commute
    (hc : ∀ {U : Over S} (h : U ⟶ H.X) (g : U ⟶ G.X) (r : U ⟶ R.X),
      h • (g • r) = g • (h • r)) (b : T ⟶ S) {W : Over T}
    (h : W ⟶ ((baseChange b).obj H).X) (g : W ⟶ ((baseChange b).obj G).X)
    (r : W ⟶ (Over.pullback b).obj R.X) :
    letI := TwistBaseChange.action b H R.X
    letI := TwistBaseChange.action b G R.X
    h • (g • r) = g • (h • r) := by
  apply (point b R.X W).injective
  rw [point_smul b H R.X, point_smul b G R.X, point_smul b G R.X, point_smul b H R.X, hc]

variable (a : R.EquivariantMap V)
  (hi : ∀ {U : Over S} (h : U ⟶ H.X) (r : U ⟶ R.X), (h • r) ≫ a.hom = r ≫ a.hom)

include hi in
lemma pullback_fixed (b : T ⟶ S) {W : Over T} (h : W ⟶ ((baseChange b).obj H).X)
    (r : W ⟶ (Over.pullback b).obj R.X) :
    letI := TwistBaseChange.action b H R.X
    (h • r) ≫ (Over.pullback b).map a.hom = r ≫ (Over.pullback b).map a.hom := by
  apply (point b V W).injective
  rw [point_map, point_map, point_smul b H R.X, hi]

/-- Descent of an invariant section commutes with arbitrary base change. -/
theorem pullback_descend (b : T ⟶ S) :
    letI : ModObj ((baseChange b).obj H).X (R.pullback b).X := TwistBaseChange.action b H R.X
    letI := TwistBaseChange.action b G V
    (D.pullback b).descend (a.pullback b) (pullback_fixed a hi b) =
      (D.descend a hi).pullback b := by
  let _ : ModObj ((baseChange b).obj H).X (R.pullback b).X := TwistBaseChange.action b H R.X
  let _ := TwistBaseChange.action b G V
  have := (D.pullback b).isTwist.effectiveEpi
  apply EquivariantMap.ext
  apply CocycleTorsor.hom_ext_of_effectiveEpi (D.pullback b).q
  refine ((D.pullback b).q_descend (a.pullback b) (pullback_fixed a hi b)).trans ?_
  let F := Over.pullback b
  change snd (F.obj P.X) (F.obj R.X) ≫ F.map a.hom =
    (LaxMonoidal.μ F P.X R.X ≫ F.map D.q) ≫ F.map (D.descend a hi).hom
  rw [Category.assoc, ← F.map_comp, q_descend, F.map_comp, Monoidal.μ_snd_assoc]

variable {P' : FppfTorsor H} {R' : FppfTorsor G} [ModObj H.X R'.X]
  (E : TwistedTorsor P' R') (u : P ⟶ P') (v : R ⟶ R')

@[reassoc] lemma q_map (hv : Compatible H v) :
    D.q ≫ (D.map E u v hv).iso.hom = (u.iso.hom ⊗ₘ v.iso.hom) ≫ E.q := by
  have he := D.lift_map E u v hv (fst P.X R.X) (snd P.X R.X)
  rw [lift_fst_snd, Category.id_comp] at he
  conv_rhs => lhs; rw [← Category.id_comp (u.iso.hom ⊗ₘ v.iso.hom),
    ← lift_fst_snd (X := P.X) (Y := R.X), CartesianMonoidalCategory.lift_map]
  exact he

lemma Compatible.pullback {v : R ⟶ R'} (hv : Compatible H v) (b : T ⟶ S) :
    letI : ModObj ((baseChange b).obj H).X (R.pullback b).X := TwistBaseChange.action b H R.X
    letI : ModObj ((baseChange b).obj H).X (R'.pullback b).X := TwistBaseChange.action b H R'.X
    Compatible ((baseChange b).obj H) (v.pullback b) := by
  have he {W : Over T} (h : W ⟶ ((baseChange b).obj H).X)
      (r : W ⟶ (Over.pullback b).obj R.X) :
      letI := TwistBaseChange.action b H R.X
      letI := TwistBaseChange.action b H R'.X
      (h • r) ≫ (Over.pullback b).map v.iso.hom =
        h • (r ≫ (Over.pullback b).map v.iso.hom) := by
    apply (point b R'.X W).injective
    rw [point_map, point_smul b H R.X, hv, point_smul b H R'.X, point_map]
  intro W h r
  exact he h r

/-- The comparison of two twists pulls back to the comparison of their pullbacks. -/
theorem pullback_map (hv : Compatible H v) (b : T ⟶ S) :
    letI : ModObj ((baseChange b).obj H).X (R.pullback b).X := TwistBaseChange.action b H R.X
    letI : ModObj ((baseChange b).obj H).X (R'.pullback b).X := TwistBaseChange.action b H R'.X
    (D.pullback b).map (E.pullback b) (u.pullback b) (v.pullback b) (hv.pullback b) =
      (D.map E u v hv).pullback b := by
  let _ : ModObj ((baseChange b).obj H).X (R.pullback b).X := TwistBaseChange.action b H R.X
  let _ : ModObj ((baseChange b).obj H).X (R'.pullback b).X := TwistBaseChange.action b H R'.X
  have := (D.pullback b).isTwist.effectiveEpi
  apply Hom.ext
  apply Iso.ext
  apply CocycleTorsor.hom_ext_of_effectiveEpi (D.pullback b).q
  refine ((D.pullback b).q_map (E.pullback b) (u.pullback b) (v.pullback b)
    (hv.pullback b)).trans ?_
  let F := Over.pullback b
  change (F.map u.iso.hom ⊗ₘ F.map v.iso.hom) ≫ LaxMonoidal.μ F P'.X R'.X ≫ F.map E.q =
    (LaxMonoidal.μ F P.X R.X ≫ F.map D.q) ≫ F.map (D.map E u v hv).iso.hom
  rw [Category.assoc, ← F.map_comp, q_map, F.map_comp, LaxMonoidal.μ_natural_assoc]

end TwistedTorsor

end Langlands.GroupScheme.FppfTorsor
