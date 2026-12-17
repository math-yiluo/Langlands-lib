import Langlands.GroupScheme.TorsorQuotientAlgebraic
import Langlands.GroupScheme.TorsorQuotientStackProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.LocalRepresentationProperties
import Langlands.AlgebraicGeometry.FppfQuasiAffineRepresentabilityDescent

/-! # The affine diagonal of a quotient by an affine group -/

noncomputable section
universe u

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Stacks

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme.FppfTorsor
namespace QuotientObject.Diagonal

variable {S : Scheme.{u}} {G : GroupScheme S} {Z : Over S} [ModObj G.X Z]

section Sections

variable {A B : QuotientObject G Z} (s : 𝟙_ (Over S) ⟶ A.P.X)

/-- Evaluation at a section of the source distinguishes arrows. -/
lemma section_ext {v w : A ⟶ B} (h : s ≫ v.e.iso.hom = s ≫ w.e.iso.hom) : v = w := by
  apply Hom.ext
  apply FppfTorsor.Hom.ext
  apply Iso.ext
  let f : A.P.EquivariantMap B.P.X := ⟨v.e.iso.hom, v.e.equivariant⟩
  let g : A.P.EquivariantMap B.P.X := ⟨w.e.iso.hom, w.e.equivariant⟩
  have e : f = g := (EquivariantMap.pointEquiv s).injective h
  exact congrArg EquivariantMap.hom e

/-- A section of the second torsor above the same target point extends to an arrow. -/
lemma section_exists (t : 𝟙_ (Over S) ⟶ B.P.X) (h : t ≫ B.a.hom = s ≫ A.a.hom) :
    ∃ v : A ⟶ B, s ≫ v.e.iso.hom = t := by
  let f : A.P.EquivariantMap B.P.X := (EquivariantMap.pointEquiv s).symm t
  have hf : s ≫ f.hom = t := (EquivariantMap.pointEquiv s).apply_symm_apply t
  let g : A.P.EquivariantMap Z := ⟨f.hom ≫ B.a.hom, by
    intro W k x
    rw [← Category.assoc, f.equivariant, B.a.equivariant, Category.assoc]⟩
  have hg : g = A.a := by
    apply (EquivariantMap.pointEquiv s).injective
    change s ≫ f.hom ≫ B.a.hom = s ≫ A.a.hom
    rw [← Category.assoc, hf, h]
  exact ⟨⟨f.toHom, congrArg EquivariantMap.hom hg⟩, hf⟩

end Sections

open ArrowDescent (tor res pr und cmp cmp_pr rmap rmap_pr_assoc proj proj_left
  actSec transfer lift_left arrow)
open QuotientObject.Descent (Obj data base underlying pull underlying_cmp underlying_comp
  value value_pull value_comm)
attribute [local instance] TwistBaseChange.action

variable {X : Over S} {A B : Obj G Z X} {U V : Over X.left}

/-- Transport a point along an arrow of the diagonal presheaf. -/
def send (v : (diagonalFiber (quotient G Z) A B).obj (op U))
    (p : U ⟶ (tor (base A)).X) : U ⟶ (tor (base B)).X :=
  transfer (P := base A) (Q := base B) (a := arrow X U) (b := arrow X U)
    (underlying (A := pull (arrow X U) A) (B := pull (arrow X U) B) v) p

lemma send_injective (p : U ⟶ (tor (base A)).X) :
    Function.Injective (fun v : (diagonalFiber (quotient G Z) A B).obj (op U) => send v p) := by
  intro v w h
  change pull (arrow X U) A ⟶ pull (arrow X U) B at v w
  apply ULift.ext
  apply section_ext (A := data (pull (arrow X U) A)) (B := data (pull (arrow X U) B))
    ((proj (arrow X U) (base A)).symm p)
  exact (proj (arrow X U) (base B)).injective h

lemma send_value (v : (diagonalFiber (quotient G Z) A B).obj (op U))
    (p : U ⟶ (tor (base A)).X) :
    (send v p).left ≫ (data B).a.hom.left = p.left ≫ (data A).a.hom.left := by
  apply pullback.hom_ext
  · let a := arrow X U
    let s := (proj a (base A)).symm p
    change pull a A ⟶ pull a B at v
    have e := value_comm v
    rw [value_pull, value_pull] at e
    change (proj a (base B) (actSec (underlying v) s)).left ≫ _ ≫ _ = p.left ≫ _ ≫ _
    rw [proj_left]
    change ((s.left ≫ und (underlying v)) ≫ pr a (base B)) ≫ value B = p.left ≫ value A
    rw [Category.assoc, Category.assoc, e, ← Category.assoc, lift_left]
  · exact (Over.w (send v p ≫ (data B).a.hom)).trans (Over.w (p ≫ (data A).a.hom)).symm

lemma send_exists (p : U ⟶ (tor (base A)).X) (q : U ⟶ (tor (base B)).X)
    (h : q.left ≫ (data B).a.hom.left = p.left ≫ (data A).a.hom.left) :
    ∃ v : (diagonalFiber (quotient G Z) A B).obj (op U), send v p = q := by
  let a := arrow X U
  let s := (proj a (base A)).symm p
  let t := (proj a (base B)).symm q
  have e : t ≫ (data (pull a B)).a.hom = s ≫ (data (pull a A)).a.hom := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change (t.left ≫ _) ≫ _ = (s.left ≫ _) ≫ _
      rw [Category.assoc, Category.assoc]
      change t.left ≫ value (pull a B) = s.left ≫ value (pull a A)
      rw [value_pull, value_pull, ← Category.assoc t.left, ← Category.assoc s.left,
        lift_left, lift_left]
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst Z.hom X.hom) h).trans
        (Category.assoc _ _ _))
    · exact (Over.w _).trans (Over.w _).symm
  obtain ⟨v, hv⟩ := section_exists (A := data (pull a A)) (B := data (pull a B)) s t e
  refine ⟨ULift.up v, ?_⟩
  change proj a (base B) (s ≫ v.e.iso.hom) = q
  rw [hv, Equiv.apply_symm_apply]

section Naturality

variable {P Q : ArrowDescent.Obj G X}

/-- Restriction of arrows commutes with the pseudofunctor's composition comparison. -/
lemma compare_map (F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u+1,u+1})
    {M N : F.obj (.mk (op X))} (g : V ⟶ U) (e : (diagonalFiber F M N).obj (op U)) :
    let a := arrow X U
    let b := arrow X V
    let k := (Over.map X.hom).map g
    let h : k ≫ a = b := Over.OverMorphism.ext (Over.w g)
    ArrowDescent.compare F k a b h M ≫ (diagonalFiber F M N).map g.op e =
      ArrowDescent.mapArrow F k e ≫ ArrowDescent.compare F k a b h N := by
  intro a b k h
  unfold ArrowDescent.mapArrow ArrowDescent.compare
  change _ ≫ pullHom (F := F) (M₁ := M) (M₂ := N) (f₁ := a) (f₂ := a) e k b b h h = _
  rw [map_eq_pullHom (F := F) (M₁ := M) (M₂ := N) (f₁ := a) (f₂ := a)
    e k b b h h, Category.assoc, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app,
    Category.comp_id]

/-- A commutative comparison square of torsor arrows gives compatible images of points. -/
lemma transfer_natural (g : V ⟶ U) (e : res (arrow X U) P ⟶ res (arrow X U) Q)
    (e' : res (arrow X V) P ⟶ res (arrow X V) Q) (p : U ⟶ (tor P).X) :
    let a := arrow X U
    let b := arrow X V
    let k := (Over.map X.hom).map g
    let h : k ≫ a = b := Over.OverMorphism.ext (Over.w g)
    cmp k a b h P ≫ e' = rmap k e ≫ cmp k a b h Q →
    transfer (P := P) (Q := Q) (a := b) (b := b) e' (g ≫ p) =
      g ≫ transfer (P := P) (Q := Q) (a := a) (b := a) e p := by
  intro a b k h square
  let s := (proj a P).symm p
  have hs : s.left ≫ pr a P = p.left := lift_left _ _ _
  have ht : s.left ≫ (tor (res a P)).X.hom = 𝟙 U.left := Over.w s
  let y : ArrowDescent.Pt (res a P) k := Over.homMk (g.left ≫ s.left) (by
    rw [Category.assoc, ht, Category.comp_id]; rfl)
  let w := (proj k (res a P)).symm y
  have hw : w.left ≫ pr k (res a P) = g.left ≫ s.left := lift_left k _ y
  have hl : (proj b P).symm (g ≫ p) = actSec (cmp k a b h P) w := by
    apply (proj b P).injective
    rw [Equiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    rw [proj_left]
    change g.left ≫ p.left = (w.left ≫ und (cmp k a b h P)) ≫ _
    rw [Category.assoc, cmp_pr, ← Category.assoc, hw, Category.assoc, hs]
  have he : und (cmp k a b h P) ≫ und e' = und (rmap k e) ≫ und (cmp k a b h Q) :=
    congrArg und square
  apply Over.OverMorphism.ext
  unfold transfer
  rw [hl, Over.comp_left, proj_left, proj_left]
  change ((w.left ≫ und (cmp k a b h P)) ≫ und e') ≫ pr b Q =
    g.left ≫ (s.left ≫ und e) ≫ pr a Q
  rw [Category.assoc w.left, he, Category.assoc, Category.assoc, cmp_pr,
    rmap_pr_assoc, ← Category.assoc, hw]
  simp only [Category.assoc]

lemma forget_square {W T : Over S} (k : W ⟶ T) (a : T ⟶ X) (b : W ⟶ X)
    (h : k ≫ a = b) (v : pull a A ⟶ pull a B) (w : pull b A ⟶ pull b B)
    (square : ArrowDescent.compare (quotient G Z) k a b h A ≫ w =
      ArrowDescent.mapArrow (quotient G Z) k v ≫ ArrowDescent.compare (quotient G Z) k a b h B) :
    cmp k a b h (base A) ≫ underlying w = rmap k (underlying v) ≫ cmp k a b h (base B) := by
  have he := congrArg underlying square
  rw [underlying_comp, underlying_comp, underlying_cmp, underlying_cmp] at he
  exact he

lemma send_natural (g : V ⟶ U) (v : (diagonalFiber (quotient G Z) A B).obj (op U))
    (p : U ⟶ (tor (base A)).X) :
    send ((diagonalFiber (quotient G Z) A B).map g.op v) (g ≫ p) = g ≫ send v p := by
  exact transfer_natural (P := base A) (Q := base B) g
    (underlying (A := pull (arrow X U) A) (B := pull (arrow X U) B) v)
    (underlying (A := pull (arrow X V) A) (B := pull (arrow X V) B)
      ((diagonalFiber (quotient G Z) A B).map g.op v)) p
    (forget_square (A := A) (B := B) ((Over.map X.hom).map g) (arrow X U) (arrow X V)
      (Over.OverMorphism.ext (Over.w g)) v _ (compare_map (quotient G Z) (M := A) (N := B) g v))

end Naturality

lemma isSheaf [IsAffineHom G.X.hom] (A B : Obj G Z X) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over X.left) (diagonalFiber (quotient G Z) A B) := by
  have := quotientStackStatement G Z
  exact X.iteratedSliceBackward.op_comp_isSheaf_of_isSheaf (Scheme.fppfTopology.over X.left)
    ((Scheme.fppfTopology.over S).over X) _ (Pseudofunctor.IsPrestack.isSheaf
      (Scheme.fppfTopology.over S) A B)

lemma affine_torsor [IsAffineHom G.X.hom] (A : Obj G Z X) : IsAffineHom (tor (base A)).X.hom := by
  have : IsAffineHom ((baseChange X.hom).obj G).X.hom :=
    MorphismProperty.pullback_snd (P := @IsAffineHom) G.X.hom X.hom inferInstance
  exact (tor (base A)).affine

section Model

variable {Y : Scheme.{u}} (b : Y ⟶ X.left) (p : Over.mk b ⟶ (tor (base A)).X)
  (B : Obj G Z X)

/-- The fibre of the second target map at the value of the chosen point. -/
abbrev model : Over Y :=
  Over.mk (pullback.snd (data B).a.hom.left (p.left ≫ (data A).a.hom.left))

/-- Separatedness of the target lets us cancel its projection from the affine composite. -/
lemma affine_target [IsAffineHom G.X.hom] [IsSeparated Z.hom] :
    IsAffineHom (data B).a.hom.left := by
  have : IsSeparated ((Over.pullback X.hom).obj Z).hom :=
    MorphismProperty.pullback_snd (P := @IsSeparated) Z.hom X.hom inferInstance
  have : IsAffineHom ((data B).a.hom.left ≫ ((Over.pullback X.hom).obj Z).hom) := by
    rw [Over.w]
    exact affine_torsor B
  exact IsAffineHom.of_comp _ ((Over.pullback X.hom).obj Z).hom

lemma affine_model [IsAffineHom G.X.hom] [IsSeparated Z.hom] :
    IsAffineHom (model (A := A) b p B).hom :=
  MorphismProperty.pullback_snd (P := @IsAffineHom) _ _ (affine_target B)

/-- The chosen point on every further test. -/
def point (T : Over Y) : (Over.map b).obj T ⟶ (tor (base A)).X :=
  Over.homMk (T.hom ≫ p.left) (by rw [Category.assoc, Over.w]; rfl)

lemma point_natural {T T' : Over Y} (i : T ⟶ T') :
    point (A := A) b p T = (Over.map b).map i ≫ point (A := A) b p T' := by
  apply Over.OverMorphism.ext
  change T.hom ≫ p.left = i.left ≫ T'.hom ≫ p.left
  rw [← Category.assoc, Over.w]

abbrev localSections (T : Over Y) :=
  (diagonalFiber (quotient G Z) A B).obj (op ((Over.map b).obj T))

/-- Evaluation lands in the fibre product because the arrow respects the target. -/
def toModel {T : Over Y} (v : localSections (A := A) b B T) : T ⟶ model (A := A) b p B :=
  let q := send (A := A) (B := B) (U := (Over.map b).obj T) v (point (A := A) b p T)
  let h : q.left ≫ (data B).a.hom.left = T.hom ≫ p.left ≫ (data A).a.hom.left :=
    (send_value (A := A) (B := B) (U := (Over.map b).obj T) v (point (A := A) b p T)).trans
      (Category.assoc _ _ _)
  Over.homMk (pullback.lift q.left T.hom h) (pullback.lift_snd _ _ _)

lemma toModel_fst {T : Over Y} (v : localSections (A := A) b B T) :
    (toModel (A := A) b p B v).left ≫
      pullback.fst (data B).a.hom.left (p.left ≫ (data A).a.hom.left) =
    (send (A := A) (B := B) (U := (Over.map b).obj T) v (point (A := A) b p T)).left :=
  pullback.lift_fst _ _ _

lemma toModel_bijective (T : Over Y) : Function.Bijective (toModel (A := A) b p B (T := T)) := by
  let f := (data B).a.hom.left
  let j := p.left ≫ (data A).a.hom.left
  let r := point (A := A) b p T
  constructor
  · intro v w h
    apply send_injective (A := A) (B := B) r
    apply Over.OverMorphism.ext
    exact (toModel_fst (A := A) b p B v).symm.trans
      ((congrArg (fun z : T ⟶ model (A := A) b p B => z.left ≫ pullback.fst f j) h).trans
        (toModel_fst (A := A) b p B w))
  · intro z
    let t := z.left ≫ pullback.fst f j
    have hz : z.left ≫ pullback.snd f j = T.hom := Over.w z
    have ht : t ≫ (data B).a.hom.left = r.left ≫ (data A).a.hom.left := by
      change (z.left ≫ pullback.fst f j) ≫ f = (T.hom ≫ p.left) ≫ (data A).a.hom.left
      rw [Category.assoc, pullback.condition, ← Category.assoc, hz, Category.assoc]
    have ho : t ≫ (tor (base B)).X.hom = ((Over.map b).obj T).hom := by
      have e := congrArg (· ≫ ((Over.pullback X.hom).obj Z).hom) ht
      rw [Category.assoc t, Category.assoc r.left, Over.w (data B).a.hom, Over.w (data A).a.hom] at e
      exact e.trans (Over.w r)
    let q : (Over.map b).obj T ⟶ (tor (base B)).X := Over.homMk t ho
    obtain ⟨v, hv⟩ := send_exists (A := A) (B := B) r q ht
    refine ⟨v, ?_⟩
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (toModel_fst (A := A) b p B v).trans (congrArg CommaMorphism.left hv)
    · exact (Over.w _).trans (Over.w z).symm

lemma toModel_natural {T T' : Over Y} (i : T ⟶ T') (v : localSections (A := A) b B T') :
    toModel (A := A) b p B (T := T)
      ((diagonalFiber (quotient G Z) A B).map ((Over.map b).map i).op v) =
      i ≫ toModel (A := A) b p B v := by
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · rw [toModel_fst, Over.comp_left, Category.assoc, toModel_fst,
      point_natural (A := A) b p i, send_natural]
    rfl
  · exact (Over.w _).trans (Over.w _).symm

/-- The diagonal is represented by the indicated pullback over any test
carrying a point of the first torsor. -/
def localModel :
    ((Over.map b).op ⋙ diagonalFiber (quotient G Z) A B).RepresentableBy (model (A := A) b p B) where
  homEquiv {T} := (Equiv.ofBijective _ (toModel_bijective (A := A) b p B T)).symm
  homEquiv_comp := by
    intro T T' i z
    let d := Equiv.ofBijective _ (toModel_bijective (A := A) b p B T)
    let e := Equiv.ofBijective _ (toModel_bijective (A := A) b p B T')
    change d.symm (i ≫ z) = (diagonalFiber (quotient G Z) A B).map ((Over.map b).map i).op (e.symm z)
    apply d.injective
    rw [Equiv.apply_symm_apply]
    exact ((toModel_natural (A := A) b p B i (e.symm z)).trans
      (congrArg (i ≫ ·) (e.apply_symm_apply z))).symm

end Model

open AlgebraicSpace (schemeYoneda)
open AlgebraicSpace.LocalRepresentation (localRepresentativeIso)
open FppfQuasiAffineRepresentabilityDescent (exists_representableBy_of_baseChange)

variable [IsAffineHom G.X.hom] [IsSeparated Z.hom] (A B : Obj G Z X)

/-- Descend representability on an affine chart along the first torsor. -/
lemma affineChart {Y : Scheme.{u}} [IsAffine Y] (b : Y ⟶ X.left) :
    ∃ W : Over Y, Nonempty ((schemeYoneda Y).obj W ≅
      (Over.map b).op ⋙ diagonalFiber (quotient G Z) A B) := by
  let F := diagonalFiber (quotient G Z) A B
  let H := (Over.map b).op ⋙ F
  have hH : Presheaf.IsSheaf (Scheme.fppfTopology.over Y) H :=
    ((Scheme.fppfTopology.overMapPullback (Type (u + 1)) b).obj ⟨F, isSheaf A B⟩).property
  let P := tor (base A)
  let π := pullback.snd P.X.hom b
  let p : Over.mk (π ≫ b) ⟶ P.X := Over.homMk (pullback.fst _ _) pullback.condition
  have : IsAffineHom P.X.hom := affine_torsor A
  have : IsAffine (Limits.pullback P.X.hom b) := isAffine_of_isAffineHom π
  let M := model (A := A) (π ≫ b) p B
  have : IsAffineHom M.hom := affine_model (A := A) (π ≫ b) p B
  have : IsAffine M.left := isAffine_of_isAffineHom M.hom
  let i : (Over.map (π ≫ b)).op ⋙ F ≅ (Over.map π).op ⋙ H :=
    (Functor.isoWhiskerRight (NatIso.op (Over.mapComp π b)) F).symm ≪≫
      Functor.associator (Over.map π).op (Over.map b).op F
  let e := (localModel (A := A) (π ≫ b) p B).ofIso i
  obtain ⟨W, f, d, _⟩ := exists_representableBy_of_baseChange
    (π := π) (F := H) (X' := M.left) (q' := M.hom) e hH
  exact ⟨Over.mk f, ⟨(Functor.RepresentableBy.equivUliftYonedaIso.{u+1} _ _) d⟩⟩

/-- Pull the glued representative back to the first torsor. Its comparison
with the local fibre product detects affineness by fpqc descent. -/
lemma affine_of_representation (W : Over X.left)
    (e : (schemeYoneda X.left).obj W ≅ diagonalFiber (quotient G Z) A B) : IsAffineHom W.hom := by
  let P := tor (base A)
  have : IsAffineHom P.X.hom := affine_torsor A
  let p : Over.mk P.X.hom ⟶ P.X := 𝟙 P.X
  let M := model (A := A) P.X.hom p B
  let d := (Functor.RepresentableBy.equivUliftYonedaIso.{u+1} _ M)
    (localModel (A := A) P.X.hom p B)
  let i := localRepresentativeIso P.X.hom W e M d
  apply MorphismProperty.of_pullback_snd_of_descendsAlong (P := @IsAffineHom)
    (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact) (g := P.X.hom)
    ⟨⟨P.surjective, P.flat⟩, inferInstance⟩
  change IsAffineHom ((Over.pullback P.X.hom).obj W).hom
  rw [← Over.w i.hom]
  exact (MorphismProperty.cancel_left_of_respectsIso (@IsAffineHom) i.hom.left M.hom).mpr
    (affine_model (A := A) P.X.hom p B)

end QuotientObject.Diagonal

open QuotientObject.Diagonal

/-- The diagonal of the quotient of a separated scheme by an affine group
is represented by affine morphisms on the full test slices. -/
theorem quotientAffineDiagonalStatement : QuotientAffineDiagonalStatement.{u} := by
  intro S G hG Z hact hZ X A B
  choose W e using fun i => affineChart A B (X.left.affineCover.f i)
  obtain ⟨I, ⟨d⟩⟩ := AlgebraicSpace.LocalRepresentation.exists_representation (isSheaf A B)
    X.left.affineCover W (fun i => Classical.choice (e i))
  exact ⟨I, ⟨d⟩, affine_of_representation A B I d⟩

end Langlands.GroupScheme.FppfTorsor
