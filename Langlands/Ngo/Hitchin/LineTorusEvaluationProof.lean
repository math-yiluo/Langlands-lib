import Langlands.Ngo.Hitchin.LineTorusEvaluation
import Langlands.Ngo.Hitchin.FramedRefinement
import Langlands.Ngo.Hitchin.TwistedWeylTorsorProof
import Langlands.GroupScheme.Torus.RelativeDiagonalizableHomLocality

/-! # Extension of twisted cameral evaluation by schematic density -/

noncomputable section
universe u v w z
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.RelativeMultiplicativeType
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin
namespace LineEvaluation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

open FramedDescent

section Glue
variable {S : Scheme.{u}} {M : Type u} [AddCommGroup M]
    (R : S.Opens) [QuasiCompact R.ι] [IsSchemeTheoreticallyDominant R.ι]
    {V : Over S} [Flat V.hom]

private abbrev Reg (R : S.Opens) (V : Over S) := Set.range V.hom ⊆ (R : Set _)

omit [QuasiCompact R.ι] [IsSchemeTheoreticallyDominant R.ι] in
private lemma reg_comp {V W : Over S} (f : W ⟶ V) (h : Reg R V) : Reg R W := by
  rintro _ ⟨x, rfl⟩
  exact h ⟨f.left x, congrArg (fun t : W.left ⟶ S => t x) (Over.w f)⟩

include R in
private lemma dense_ext {x y : V ⟶ (diagonalizable S M).X}
    (h : ∀ {W : Over S} (p : W ⟶ V), Reg R W → p ≫ x = p ≫ y) : x = y := by
  let U := V.hom ⁻¹ᵁ R
  have hp := isPullback_morphismRestrict V.hom R
  have : IsSchemeTheoreticallyDominant U.ι := .of_isPullback hp
  have : QuasiCompact U.ι := MorphismProperty.of_isPullback hp inferInstance
  have hr : Reg R (testOpen V U) := by
    rintro _ ⟨r, rfl⟩
    exact r.property
  have e := congrArg (pointsEquiv S M _) (h (incl V U) hr)
  rw [pointsEquiv_comp, pointsEquiv_comp] at e
  apply (pointsEquiv S M V).injective
  apply MonoidHom.ext
  intro m
  apply Units.ext
  apply U.ι.app_injective ⊤
  exact congrArg Units.val (DFunLike.congr_fun e m)

private lemma extend (r : ∀ {W : Over S}, (W ⟶ V) → Reg R W → (W ⟶ (diagonalizable S M).X))
    (rn : ∀ {W W' : Over S} (p : W ⟶ V) (q : W' ⟶ W) (hw : Reg R W),
      q ≫ r p hw = r (q ≫ p) (reg_comp R q hw))
    (U : V.left → V.left.Opens) (hU : ∀ i, i ∈ U i)
    (loc : ∀ i, ∃ g : testOpen V (U i) ⟶ (diagonalizable S M).X,
      ∀ {W : Over S} (p : W ⟶ testOpen V (U i)) (hw : Reg R W),
        p ≫ g = r (p ≫ incl V (U i)) hw) :
    ∃ g : V ⟶ (diagonalizable S M).X, ∀ {W : Over S} (p : W ⟶ V) (hw : Reg R W),
      p ≫ g = r p hw := by
  choose g hg using loc
  have compat (i j : V.left) : pullback.fst (U i).ι (U j).ι ≫ (g i).left =
      pullback.snd (U i).ι (U j).ι ≫ (g j).left := by
    let P : Over S := Over.mk (pullback.fst (U i).ι (U j).ι ≫ (U i).ι ≫ V.hom)
    have : Flat P.hom := inferInstanceAs (Flat (pullback.fst (U i).ι (U j).ι ≫ (U i).ι ≫ V.hom))
    let a : P ⟶ testOpen V (U i) := Over.homMk (pullback.fst _ _) rfl
    let b : P ⟶ testOpen V (U j) := Over.homMk (pullback.snd _ _) (by
      change pullback.snd _ _ ≫ (U j).ι ≫ V.hom = pullback.fst _ _ ≫ (U i).ι ≫ V.hom
      rw [pullback.condition_assoc])
    have hab : a ≫ incl V (U i) = b ≫ incl V (U j) := Over.OverMorphism.ext pullback.condition
    suffices a ≫ g i = b ≫ g j from congrArg CommaMorphism.left this
    apply dense_ext R
    intro W p hw
    rw [← Category.assoc, ← Category.assoc p b, hg _ _ hw, hg _ _ hw,
      Category.assoc, Category.assoc, hab]
  have hu : TopologicalSpace.IsOpenCover U :=
    eq_top_iff.mpr fun i _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hU i⟩
  let 𝒰 := V.left.openCoverOfIsOpenCover U hu
  let gl := 𝒰.glueMorphisms (fun i => (g i).left) compat
  have hgl (i : V.left) : (U i).ι ≫ gl = (g i).left := 𝒰.ι_glueMorphisms _ compat i
  let G : V ⟶ (diagonalizable S M).X := Over.homMk gl (by
    apply Scheme.Cover.hom_ext 𝒰
    intro i
    change (U i).ι ≫ gl ≫ _ = (U i).ι ≫ V.hom
    rw [reassoc_of% (hgl i)]
    exact Over.w (g i))
  have hG (i : V.left) : incl V (U i) ≫ G = g i := Over.OverMorphism.ext (hgl i)
  refine ⟨G, ?_⟩
  intro W p hw
  let D (i : W.left) := p.left ⁻¹ᵁ U (p.left i)
  have hD : TopologicalSpace.IsOpenCover D :=
    eq_top_iff.mpr fun i _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hU (p.left i)⟩
  apply FramedDescent.hom_ext D hD
  intro i
  let j := p.left i
  let b : testOpen W (D i) ⟶ testOpen V (U j) := Over.homMk (p.left ∣_ U j) (by
    change (p.left ∣_ U j) ≫ (U j).ι ≫ V.hom = (D i).ι ≫ W.hom
    rw [morphismRestrict_ι_assoc, Over.w])
  have hb : incl W (D i) ≫ p = b ≫ incl V (U j) :=
    Over.OverMorphism.ext (morphismRestrict_ι _ _).symm
  rw [rn _ _ hw, ← Category.assoc, hb, Category.assoc, hG, hg]

end Glue

section Universal
variable {B : Scheme.{u}} {X A : Over B} {P T C : Over X.left} {π : T ⟶ C}
  {rs : C.left.Opens} {J : CommGroupScheme C.left} {M : Type u} [AddCommGroup M]
  {V W : Over (family X A).left} (a : Parameter X C A)

set_option quotPrecheck false
local notation "Y" => splitCameralCover X P π a
local notation "G" => (centralizer X J a).X
local notation "U" => regularOpen X rs a
local notation "S" => (family X A).left
local notation "D" => (diagonalizable S M).X
local notation "F₀" => RegularTorusFrame ⊤ π P

private lemma fr_ext {V : Over C.left} {F F' : RegularTorusFrame rs π P V}
    (hb : F.b = F'.b) (hw : F.w = F'.w) : F = F' := by
  cases F
  cases F'
  congr

private def frameOf (l : V ⟶ Y) : F₀ ((Over.map a.left).obj V) where
  b := l.left ≫ SplitCameralPairProof.toral X P π a
  w := l.left ≫ SplitCameralPairProof.frame X P π a
  toral := by
    change _ = V.hom ≫ a.left
    rw [← Over.w l]
    simp only [SplitCameralPairProof.toral, Category.assoc, (cameral_isPullback X π a).w]
    rfl
  regular := fun _ _ => trivial
  outer := by
    change _ = (V.hom ≫ a.left) ≫ C.hom
    rw [Category.assoc V.hom, Over.w a, ← Over.w l]
    simp only [Category.assoc, (SplitCameralPairProof.frame_square X P π a).w]
    rfl

private def pair (F : F₀ ((Over.map a.left).obj V)) (g : V ⟶ G) : V ⟶ Y ⊗ G :=
  lift (Over.homMk (F.splitPoint X a) (F.splitPoint_base X a)) g

private lemma pair_nat (F : F₀ ((Over.map a.left).obj V)) (g : V ⟶ G) (p : W ⟶ V) :
    pair a (F.restrict ((Over.map a.left).map p)) (p ≫ g) = p ≫ pair a F g := by
  unfold pair
  rw [comp_lift]
  exact congrArg (fun z => lift z (p ≫ g)) (Over.OverMorphism.ext (F.splitPoint_restrict X a p))

private lemma frame_pair (F : F₀ ((Over.map a.left).obj V)) (g : V ⟶ G) :
    (frameOf a (fst Y G)).restrict ((Over.map a.left).map (pair a F g)) = F := by
  have h : pair a F g ≫ fst Y G = Over.homMk (F.splitPoint X a) (F.splitPoint_base X a) :=
    lift_fst _ _
  have hf : (pair a F g).left ≫ (fst Y G).left = F.splitPoint X a := congrArg CommaMorphism.left h
  apply fr_ext <;> simp only [RegularTorusFrame.restrict, frameOf, Over.map_map_left,
    ← Category.assoc, hf]
  · exact (F.splitPoint_spec X a).2.1
  · exact (F.splitPoint_spec X a).2.2

private lemma split_flat [Flat π.left] [Etale P.hom] [Flat J.X.hom] :
    Flat (Y ⊗ G).hom := by
  have : Flat (G).hom := inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
  change Flat (pullback.fst (Y).hom (G).hom ≫ (Y).hom)
  infer_instance

private def narrow (F : F₀ ((Over.map a.left).obj V)) (hv : Reg U V) :
    RegularTorusFrame rs π P ((Over.map a.left).obj V) where
  b := F.b
  w := F.w
  toral := F.toral
  regular := fun _ ⟨z, e⟩ => e ▸ hv ⟨z, rfl⟩
  outer := F.outer

variable (H : RegularTorusChart rs π P J M)

private def val (F : F₀ ((Over.map a.left).obj V)) (g : V ⟶ G) (hv : Reg U V) : V ⟶ D :=
  (pointsEquiv S M V).symm (H.chart X a V (narrow a F hv) g)

private lemma val_nat (F : F₀ ((Over.map a.left).obj V)) (g : V ⟶ G) (hv : Reg U V)
    (p : W ⟶ V) : p ≫ val a H F g hv = val a H (F.restrict ((Over.map a.left).map p))
      (p ≫ g) (reg_comp U p hv) := by
  apply (pointsEquiv S M W).injective
  rw [pointsEquiv_comp, val, val, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  simp only [RegularTorusChart.chart, MulEquiv.trans_apply]
  apply MonoidHom.ext
  intro m
  exact (H.natural (narrow a F hv) ((Over.map a.left).map p)
    (baseChangePointsEquiv a.left J.toGrp V g) m.toAdd).symm

private def Locally : Prop :=
  ∀ {V : Over S} (F : F₀ ((Over.map a.left).obj V)) (g : V ⟶ G),
    ∃ U' : V.left → V.left.Opens, (∀ i, i ∈ U' i) ∧
      ∀ i, ∃ l : testOpen V (U' i) ⟶ D,
        ∀ {W : Over S} (p : W ⟶ testOpen V (U' i)) (hw : Reg U W),
          let t := p ≫ incl V (U' i)
          p ≫ l = val a H (F.restrict ((Over.map a.left).map t)) (t ≫ g) hw

private lemma rest {L : Over S} (F : F₀ ((Over.map a.left).obj V)) (p : W ⟶ V) (q : L ⟶ W) :
    (F.restrict ((Over.map a.left).map p)).restrict ((Over.map a.left).map q) =
      F.restrict ((Over.map a.left).map (q ≫ p)) := by
  apply fr_ext <;> exact (Category.assoc _ _ _).symm

variable [Flat π.left] [Etale P.hom] [Flat J.X.hom]
    [hq : QuasiCompact (regularOpen X rs a).ι]
    [hd : IsSchemeTheoreticallyDominant (regularOpen X rs a).ι]

include hq hd

private lemma global (he : Locally a H) :
    ∃ t : Y ⊗ G ⟶ D, ∀ {V : Over S} (F : F₀ ((Over.map a.left).obj V)) (g : V ⟶ G)
      (hv : Reg U V), pair a F g ≫ t = val a H F g hv := by
  have : Flat (Y ⊗ G).hom := split_flat a
  let F := frameOf a (fst Y G)
  let g := snd Y G
  let r {W : Over S} (p : W ⟶ Y ⊗ G) (hw : Reg U W) :=
    val a H (F.restrict ((Over.map a.left).map p)) (p ≫ g) hw
  obtain ⟨U', hU', hl⟩ := he F g
  obtain ⟨t, ht⟩ := extend U r (by
    intro W W' p q hw
    unfold r
    rw [val_nat, rest, ← Category.assoc q p g]) U' hU' hl
  refine ⟨t, ?_⟩
  intro V F' g' hv
  rw [ht _ hv]
  unfold r F g
  rw [frame_pair, show pair a F' g' ≫ snd Y G = g' from lift_snd _ _]

private lemma eval_exists (he : Locally a H) :
    ∃ e : TorusEvaluation X π P J M a, e.Extends H := by
  obtain ⟨t, ht⟩ := global a H he
  let d {V : Over S} (F : F₀ ((Over.map a.left).obj V)) (g : V ⟶ G) : V ⟶ D := pair a F g ≫ t
  have nat {V W : Over S} (F : F₀ ((Over.map a.left).obj V)) (g : V ⟶ G) (p : W ⟶ V) :
      p ≫ d F g = d (F.restrict ((Over.map a.left).map p)) (p ≫ g) := by
    unfold d
    rw [pair_nat, Category.assoc]
  have mul_flat {V : Over S} [Flat V.hom] (F : F₀ ((Over.map a.left).obj V)) (g g' : V ⟶ G) :
      d F (g * g') = d F g * d F g' := by
    apply dense_ext U
    intro W p hw
    rw [MonObj.comp_mul, nat, nat, nat, MonObj.comp_mul]
    unfold d
    rw [ht _ _ hw, ht _ _ hw, ht _ _ hw]
    unfold val
    rw [map_mul, map_mul]
  have mul {V : Over S} (F : F₀ ((Over.map a.left).obj V)) (g g' : V ⟶ G) :
      d F (g * g') = d F g * d F g' := by
    have : Flat (Y ⊗ G).hom := split_flat a
    have : Flat (G).hom := inferInstanceAs (Flat (pullback.snd J.X.hom a.left))
    have : Flat ((Y ⊗ G) ⊗ G).hom :=
      inferInstanceAs (Flat (pullback.fst (Y ⊗ G).hom (G).hom ≫ (Y ⊗ G).hom))
    let p := fst (Y ⊗ G) G
    let m := lift (pair a F g) g'
    let F' := (frameOf a (fst Y G)).restrict ((Over.map a.left).map p)
    have f : F'.restrict ((Over.map a.left).map m) = F := by
      unfold F' m p
      rw [rest, lift_fst, frame_pair]
    have em := congrArg (m ≫ ·) (mul_flat F' (p ≫ snd Y G) (snd (Y ⊗ G) G))
    rw [MonObj.comp_mul, nat, nat, nat, MonObj.comp_mul, f, ← Category.assoc m p,
      show m ≫ p = pair a F g from lift_fst _ _, show pair a F g ≫ snd Y G = g from lift_snd _ _,
      show m ≫ snd (Y ⊗ G) G = g' from lift_snd _ _] at em
    exact em
  let e : TorusEvaluation X π P J M a := {
    ev := fun {V} F => (pointsEquiv S M V).toMonoidHom.comp (MonoidHom.mk' (d F) (mul F))
    natural := by
      intro V W F p g χ
      change pointsEquiv S M W (d _ (p ≫ g)) _ = Units.map _ (pointsEquiv S M V (d F g) _)
      rw [← nat, pointsEquiv_naturality] }
  refine ⟨e, ?_⟩
  intro V F g
  have hv : Reg U V := by
    rintro _ ⟨v, rfl⟩
    exact F.regular ⟨v, rfl⟩
  change pointsEquiv S M V (pair a F.widen g ≫ t) = _
  rw [ht _ _ hv, val, MulEquiv.apply_symm_apply]
  rfl

private lemma same_units (l r : ∀ {V : Over S}, F₀ ((Over.map a.left).obj V) →
      (V ⟶ G) → Γ(V.left, ⊤)ˣ)
    (ln : ∀ {V W : Over S} (F : F₀ ((Over.map a.left).obj V)) (g : V ⟶ G) (p : W ⟶ V),
      l (F.restrict ((Over.map a.left).map p)) (p ≫ g) = Units.map p.left.appTop.hom.toMonoidHom (l F g))
    (rn : ∀ {V W : Over S} (F : F₀ ((Over.map a.left).obj V)) (g : V ⟶ G) (p : W ⟶ V),
      r (F.restrict ((Over.map a.left).map p)) (p ≫ g) = Units.map p.left.appTop.hom.toMonoidHom (r F g))
    (hr : ∀ {V : Over S} (F : RegularTorusFrame rs π P ((Over.map a.left).obj V)) (g : V ⟶ G),
      l F.widen g = r F.widen g) (F : F₀ ((Over.map a.left).obj V)) (g : V ⟶ G) : l F g = r F g := by
  let Z := Y ⊗ G
  have : Flat Z.hom := split_flat a
  let E := frameOf a (fst Y G)
  let j := snd Y G
  have h : l E j = r E j := by
    let O := Z.hom ⁻¹ᵁ U
    have hp := isPullback_morphismRestrict Z.hom U
    have : IsSchemeTheoreticallyDominant O.ι := .of_isPullback hp
    have : QuasiCompact O.ι := MorphismProperty.of_isPullback hp inferInstance
    have hv : Reg U (testOpen Z O) := by
      rintro _ ⟨v, rfl⟩
      exact v.property
    let i := incl Z O
    have eq : l (E.restrict ((Over.map a.left).map i)) (i ≫ j) =
        r (E.restrict ((Over.map a.left).map i)) (i ≫ j) := hr (narrow a (E.restrict ((Over.map a.left).map i)) hv) (i ≫ j)
    rw [ln, rn] at eq
    apply Units.ext
    apply O.ι.app_injective ⊤
    exact congrArg Units.val eq
  have eq := congrArg (Units.map (pair a F g).left.appTop.hom.toMonoidHom) h
  rw [← ln, ← rn] at eq
  unfold E j at eq
  rwa [frame_pair, show pair a F g ≫ snd Y G = g from lift_snd _ _] at eq

private lemma uniqueness (e e' : TorusEvaluation X π P J M a) (he : e.Extends H)
    (he' : e'.Extends H) : e = e' := by
  have ev : @e.ev = @e'.ev := by
    funext V F
    apply MonoidHom.ext
    intro g
    apply MonoidHom.ext
    intro χ
    refine same_units (rs := rs) a (fun {_} F g => e.ev F g χ) (fun {_} F g => e'.ev F g χ)
      (fun {_ _} F g p => e.natural F p g χ.toAdd) (fun {_ _} F g p => e'.natural F p g χ.toAdd) ?_ F g
    intro V F g
    rw [he, he']
  cases e
  cases e'
  congr

variable {Θ : Type v} [Group Θ] {L : GroupScheme X.left} {I : Type w} {N : Type z}
  [AddCommGroup N] {R : RootDatum I M N} (δ : Θ →* R.Aut) (Z : DeckSections P L (weylAction δ))
  (α : SchemeAction L T) (hπ : α.IsInvariant π)

omit hq hd [Flat π.left] [Etale P.hom] [Flat J.X.hom] in
private lemma move_res {V V' : Over C.left} (F : RegularTorusFrame ⊤ π P V)
    (q : SemidirectProduct R.weylGroup Θ (weylAction δ)) (p : V' ⟶ V) :
    (F.move Z α hπ q).restrict p = (F.restrict p).move Z α hπ q := by
  let i := (Over.map C.hom).map p
  have ho : (F.restrict p).outerPoint = i ≫ F.outerPoint := Over.OverMorphism.ext rfl
  have ht : (F.restrict p).toralPoint = i ≫ F.toralPoint := Over.OverMorphism.ext rfl
  apply fr_ext
  · change (i ≫ α.act (F.outerPoint ≫ Z.coord q.left⁻¹) F.toralPoint).left =
      (α.act ((F.restrict p).outerPoint ≫ Z.coord q.left⁻¹) (F.restrict p).toralPoint).left
    rw [SchemeAction.naturality, ho, ht, Category.assoc]
  · change (i ≫ F.outerPoint ≫ (Z.deck q.right⁻¹).asIso.hom).left =
      ((F.restrict p).outerPoint ≫ (Z.deck q.right⁻¹).asIso.hom).left
    rw [ho, Category.assoc]

private lemma deck (hH : H.RespectsDeck δ Z α hπ) (e : TorusEvaluation X π P J M a)
    (he : e.Extends H) : e.RespectsDeck δ Z α hπ := by
  intro V F q g χ
  let χ' := (weylLift δ q).weightEquiv χ
  refine same_units (rs := rs) a (fun {_} F g => e.ev (F.move Z α hπ q) g (.ofAdd χ))
    (fun {_} F g => e.ev F g (.ofAdd χ')) ?_ (fun {_ _} F g p => e.natural F p g χ') ?_ F g
  · intro V W F g p
    rw [← move_res]
    exact e.natural _ p g χ
  · intro V F g
    change e.ev (F.move Z α hπ q).widen g _ = _
    rw [he, he]
    exact hH F q (baseChangePointsEquiv a.left J.toGrp V g) χ

lemma assemble (hH : H.RespectsDeck δ Z α hπ) (he : Locally a H) :
    ∃! e : TorusEvaluation X π P J M a, e.RespectsDeck δ Z α hπ ∧ e.Extends H := by
  obtain ⟨e, h⟩ := eval_exists a H he
  exact ⟨e, ⟨deck a H δ Z α hπ hH e h, h⟩, fun e' h' => uniqueness a H e' e h'.2 h⟩

end Universal

section Change

variable {B B' : Scheme.{u}} {X : Over B} {X' : Over B'} {C T P : Over X.left}
  {rs : C.left.Opens} {π : T ⟶ C} {J : CommGroupScheme C.left} {M : Type u} [AddCommGroup M]
  (H : RegularTorusChart rs π P J M)

/-- Local extension of character values. The map `b` factors the test through
one member of the open cover. -/
private def LocalValues : Prop :=
  ∀ {V : Over C.left} (F : RegularTorusFrame ⊤ π P V) (g : V ⟶ J.X),
    ∃ U : V.left → V.left.Opens, (∀ i, i ∈ U i) ∧
      ∀ i, ∃ x : Multiplicative M →* Γ((U i).toScheme, ⊤)ˣ,
        ∀ {W : Over C.left} (p : W ⟶ V) (b : W.left ⟶ (U i).toScheme), b ≫ (U i).ι = p.left →
          ∀ E : RegularTorusFrame rs π P W, E.b = p.left ≫ F.b → E.w = p.left ≫ F.w →
            H.ev E (p ≫ g) = (Units.map b.appTop.hom.toMonoidHom).comp x

private lemma pull_values (q : X'.left ⟶ X.left) (h : LocalValues H) :
    LocalValues (H.pullback q) := by
  intro V F g
  let t := pullback.fst C.hom q
  let F₀ := RegularTorusFrame.project (rs := ⊤) q F
  let g₀ := baseChangePointsEquiv t J.toGrp V g
  obtain ⟨U, hu, hx⟩ := h F₀ g₀
  refine ⟨U, hu, ?_⟩
  intro i
  obtain ⟨x, hxi⟩ := hx i
  refine ⟨x, ?_⟩
  intro W p b hb E h₁ h₂
  have e := hxi ((Over.map t).map p) b hb (E.project q) (by
    change E.b ≫ pullback.fst T.hom q = p.left ≫ F.b ≫ pullback.fst T.hom q
    rw [h₁, Category.assoc]) (by
    change E.w ≫ pullback.fst P.hom q = p.left ≫ F.w ≫ pullback.fst P.hom q
    rw [h₂, Category.assoc])
  change H.ev (E.project q) (baseChangePointsEquiv t J.toGrp W (p ≫ g)) = _
  rw [GroupScheme.baseChangePointsEquiv_naturality]
  exact e

private lemma specialize {A : Over B} (a : Parameter X C A) (h : LocalValues H) :
    Locally a H := by
  intro V F g
  obtain ⟨U, hu, hx⟩ := h F (baseChangePointsEquiv a.left J.toGrp V g)
  refine ⟨U, hu, ?_⟩
  intro i
  obtain ⟨x, hxi⟩ := hx i
  refine ⟨(pointsEquiv _ M (testOpen V (U i))).symm x, ?_⟩
  intro W p hw t
  apply (pointsEquiv _ M W).injective
  rw [pointsEquiv_comp, MulEquiv.apply_symm_apply, val, MulEquiv.apply_symm_apply]
  let E := narrow a (F.restrict ((Over.map a.left).map t)) hw
  change _ = H.ev E (baseChangePointsEquiv a.left J.toGrp W (t ≫ g))
  rw [GroupScheme.baseChangePointsEquiv_naturality]
  exact (hxi ((Over.map a.left).map t) p.left rfl E rfl rfl).symm

end Change

section Line

variable {B : Scheme.{u}} {X : Over B} {k : Type u} [Field k]
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {R : RootDatum I M N} {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {δ : Θ →* R.Aut} {f : X.left ⟶ Spec (.of k)} {A : ToralTwist f ρ δ}
  {P : Over X.left} (s : ρ.F.obj (op P))
  {J : CommGroupScheme A.base.bundle.left} (e : Cameral.Evaluation A J.toGrp)
  (he : e.Regular) {d : ToralDilation k R} (E : A.Dilation d) (D : LineBundle X.left)
  {σ : Dilation ((Over.map A.base.bundle.hom).obj J.X)}
  (h : GroupDilation J.toGrp (.ofGm E.baseAction) σ)

local notation "Q" => scalarTwist (Dilation.ofGm E.baseAction) D
local notation "T" => scalarTwist (Dilation.ofGm E.spaceAction) D
local notation "L" => scalarTwist σ D

private def unframed {V : Over A.base.bundle.left}
    (F : RegularTorusFrame ⊤ A.cover P V) (g : V ⟶ J.X) : Multiplicative M →* Γ(V.left, ⊤)ˣ :=
  e.eval (Cameral.Frame.ofLift (ρ.F.map F.outerPoint.op s) ⟨F.toralPoint, F.toralPoint_base⟩) g

private lemma unframed_nat {V V' : Over A.base.bundle.left}
    (F : RegularTorusFrame ⊤ A.cover P V) (F' : RegularTorusFrame ⊤ A.cover P V')
    (g : V ⟶ J.X) (g' : V' ⟶ J.X) (b : V'.left ⟶ V.left)
    (hb : F'.b = b ≫ F.b) (hw : F'.w = b ≫ F.w) (hg : g'.left = b ≫ g.left) :
    unframed s e F' g' = (Units.map b.appTop.hom.toMonoidHom).comp (unframed s e F g) := by
  let i : V' ⟶ V := Over.homMk b (by rw [← F.toral, ← Category.assoc, ← hb, F'.toral])
  have hf : F' = F.restrict i := fr_ext hb hw
  have hj : g' = i ≫ g := Over.OverMorphism.ext hg
  rw [hf, hj]
  let c := fun {W : Over A.base.bundle.left} (G : RegularTorusFrame ⊤ A.cover P W) =>
    Cameral.Frame.ofLift (ρ.F.map G.outerPoint.op s) ⟨G.toralPoint, G.toralPoint_base⟩
  have hc : c (F.restrict i) =
      (c F).restrict ((Over.map A.base.bundle.hom).map i) (map_basePoint i) := by
    apply Cameral.Frame.ext_lift
    · change ρ.F.map (((Over.map A.base.bundle.hom).map i) ≫ F.outerPoint).op s = _
      rw [op_comp, ρ.F.map_comp]
      rfl
    · unfold c
      rw [Cameral.Frame.ofLift_lift, Cameral.Frame.restrict_lift, Cameral.Frame.ofLift_lift]
      rfl
  apply MonoidHom.ext
  intro m
  have hn := e.naturality ((Over.map A.base.bundle.hom).map i) (map_basePoint i) (c F) g m.toAdd
  rw [← hc] at hn
  exact hn

variable {V : Over (E.twistedBase D).left}

private def readFrame (F : RegularTorusFrame ⊤ (E.twistedCover D) P V)
    (l : LineFrame D ((Over.map (E.twistedBase D).hom).obj V)) :
    RegularTorusFrame ⊤ A.cover P (Over.mk ((Q).chart l (𝟙 _ ≫ basePoint V)).left) where
  b := ((T).chart l F.toralPoint).left
  w := F.w
  toral := by
    have ht := Dilation.Equivariant.map_chart E.cover_equivariant
      (scalarTwist _ D) (scalarTwist _ D) l F.toralPoint
    change (Q).chart l (F.toralPoint ≫ E.twistedCover D) = _ at ht
    rw [F.toralPoint_base] at ht
    rw [Category.id_comp]
    exact congrArg Over.Hom.left ht.symm
  regular := fun _ _ => trivial
  outer := F.outer.trans (Over.w ((Q).chart l (𝟙 _ ≫ basePoint V))).symm

private def framed (F : RegularTorusFrame ⊤ (E.twistedCover D) P V)
    (l : LineFrame D ((Over.map (E.twistedBase D).hom).obj V))
    (g : V ⟶ (h.commGroup L Q).X) : Multiplicative M →* Γ(V.left, ⊤)ˣ :=
  unframed s e (readFrame E D F l) (h.coord L Q V (𝟙 _) l g)

private lemma framed_nat {W : Over (E.twistedBase D).left}
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P V) (p : W ⟶ V)
    (l : LineFrame D ((Over.map (E.twistedBase D).hom).obj V)) (g : V ⟶ (h.commGroup L Q).X) :
    framed s e E D h (F.restrict p) (l.restrict ((Over.map (E.twistedBase D).hom).map p)) (p ≫ g) =
      (Units.map p.left.appTop.hom.toMonoidHom).comp (framed s e E D h F l g) := by
  let i := (Over.map (E.twistedBase D).hom).map p
  unfold framed
  refine unframed_nat s e (readFrame E D F l) (readFrame E D (F.restrict p) (l.restrict i))
    (h.coord L Q V (𝟙 _) l g) (h.coord L Q W (𝟙 _) (l.restrict i) (p ≫ g)) p.left ?_ rfl ?_
  · have ht : (F.restrict p).toralPoint = i ≫ F.toralPoint := Over.OverMorphism.ext rfl
    change ((T).chart (l.restrict i) (F.restrict p).toralPoint).left = (i ≫ (T).chart l F.toralPoint).left
    rw [ht, (T).chart_natural]
  · have hg : h.total L Q W (p ≫ g) = i ≫ h.total L Q V g := Over.OverMorphism.ext rfl
    rw [h.coord_left, h.coord_left, Category.id_comp, Category.id_comp, hg, ← (L).chart_natural]
    rfl

private lemma line_values (H : RegularTorusChart (E.twistedRegular D) (E.twistedCover D) P
    (h.commGroup L Q) M) (ht : (cameralTorusChart s e he).IsLineTwist E D h H) : LocalValues H := by
  intro V F g
  let Z := (Over.map (E.twistedBase D).hom).obj V
  let U := frameOpen D Z
  refine ⟨U, mem_frameOpen D Z, ?_⟩
  intro i
  let j := incl V (U i)
  let k : (Over.map (E.twistedBase D).hom).obj (testOpen V (U i)) ⟶ testOpen Z (U i) :=
    Over.homMk (𝟙 _) ((Category.id_comp _).trans (Category.assoc _ _ _).symm)
  let l := (FramedDescent.frame D Z i).restrict k
  refine ⟨framed s e E D h (F.restrict j) l (j ≫ g), ?_⟩
  intro W p b hb F' ht' hw
  let t : W ⟶ testOpen V (U i) := Over.homMk b (by
    change b ≫ (U i).ι ≫ V.hom = W.hom
    rw [← Category.assoc, hb, Over.w])
  have hp : t ≫ j = p := Over.OverMorphism.ext hb
  have hF : (F.restrict j).restrict t = F'.widen := by
    apply fr_ext
    · change b ≫ (U i).ι ≫ F.b = F'.b
      rw [← Category.assoc, hb, ht']
    · change b ≫ (U i).ι ≫ F.w = F'.w
      rw [← Category.assoc, hb, hw]
  have hn := framed_nat s e E D h (F.restrict j) t l (j ≫ g)
  rw [hF, ← Category.assoc, hp] at hn
  rw [ht F' (l.restrict ((Over.map (E.twistedBase D).hom).map t))]
  exact hn

end Line
end LineEvaluation

open LineEvaluation in
set_option maxHeartbeats 1200000 in
theorem lineTorusEvaluation : LineTorusEvaluationStatement.{u,v,w,z} := by
  intro B₀ B X₀ X q k _ M _ I _ N _ R Θ _ ρ δ f U P₀ s Jc e he d E D σ h J₀ H₀ hH
    p C π P rs J H _ _ _ A a _ _ L Z α hπ hdeck
  exact assemble a H δ Z α hπ hdeck (specialize H a (pull_values H₀ q
    (line_values s e he E D h H₀ hH)))

end Langlands.Ngo.Hitchin
