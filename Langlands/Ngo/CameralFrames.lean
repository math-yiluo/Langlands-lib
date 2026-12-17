import Langlands.Ngo.CameralTorus
import Langlands.GroupScheme.ConstantFiniteSections

/-! # The torsor of frames and cameral lifts over a regular parameter -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme CategoryTheory.Limits
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo

universe u v w z

variable {D : Type v} [Group D] {S B : Scheme.{u}} {ρ : EtaleRightTorsor S D}
  {R : Type u} [CommRing R] {X : Type u} [AddCommGroup X] {I : Type w} {Y : Type z}
  [AddCommGroup Y] {P : RootDatum I X Y} {f : S ⟶ Spec (CommRingCat.of R)}
  {a : D →* P.Aut} [Finite I] {A : ToralTwist f ρ a}

attribute [local instance] finite_weylGroup

namespace ToralTwist

variable {r : B ⟶ S} (W : A.Weyl) {c : Over.mk r ⟶ A.base.bundle}

namespace Weyl

variable (a) in
/-- The pointwise action of a locally constant label on a locally constant Weyl element. -/
def twistLabel {T : Over S} (h : LocallyConstant T.left D)
    (w : LocallyConstant T.left P.weylGroup) : LocallyConstant T.left P.weylGroup :=
  ⟨fun t => weylAction a (h t) (w t),
    h.isLocallyConstant.comp₂ w.isLocallyConstant (fun d v => weylAction a d v)⟩

omit [Finite I] in
@[simp]
theorem twistLabel_apply {T : Over S} (h : LocallyConstant T.left D)
    (w : LocallyConstant T.left P.weylGroup) (t : T.left) :
    twistLabel a h w t = weylAction a (h t) (w t) := rfl

/-- Change of frame by a locally constant label, on sections of the constant Weyl group. -/
theorem chart_act_sectionOf {T : Over S} (s : ρ.F.obj (op T)) (h : LocallyConstant T.left D)
    (w : LocallyConstant T.left P.weylGroup) :
    W.chart (ρ.act s h) (ConstantFinite.sectionOf w) =
      W.chart s (ConstantFinite.sectionOf (twistLabel a h w)) := by
  let hw : LocallyConstant T.left (D × P.weylGroup) :=
    ⟨fun t => (h t, w t), h.isLocallyConstant.comp₂ w.isLocallyConstant Prod.mk⟩
  apply ConstantFinite.hom_ext_of_const hw
  intro U g q hq
  have h1 : h.comap g.left.base.hom = LocallyConstant.const U.left q.1 :=
    LocallyConstant.ext fun t => congrArg Prod.fst (DFunLike.congr_fun hq t)
  have h2 : w.comap g.left.base.hom = LocallyConstant.const U.left q.2 :=
    LocallyConstant.ext fun t => congrArg Prod.snd (DFunLike.congr_fun hq t)
  have h3 : (twistLabel a h w).comap g.left.base.hom =
      LocallyConstant.const U.left (weylAction a q.1 q.2) :=
    LocallyConstant.ext fun t => congrArg₂ (fun d v => weylAction a d v)
      (DFunLike.congr_fun h1 t) (DFunLike.congr_fun h2 t)
  rw [W.naturality, W.naturality, ρ.restrict_act, ConstantFinite.comp_sectionOf,
    ConstantFinite.comp_sectionOf, h1, h2, h3, ConstantFinite.sectionOf_const,
    ConstantFinite.sectionOf_const, W.changeFrame]

end Weyl

variable (c)

/-- The presheaf of cameral lifts of the parameter, on tests over `B`. -/
def liftPresheaf : (Over B)ᵒᵖ ⥤ Type u where
  obj T := LiftOver c T.unop
  map m := ↾(restrictLift m.unop)
  map_id T := by
    ext x
    change ((Over.map r).map (𝟙 T.unop) ≫ x.val).left = x.val.left
    rw [CategoryTheory.Functor.map_id, Category.id_comp]
  map_comp m m' := by
    ext x
    change ((Over.map r).map (m'.unop ≫ m.unop) ≫ x.val).left =
      ((Over.map r).map m'.unop ≫ (Over.map r).map m.unop ≫ x.val).left
    rw [CategoryTheory.Functor.map_comp, Category.assoc]

/-- The scheme of cameral lifts over `B`, the fibre product of the parameter and the cover. -/
def liftScheme : Over B := Over.mk (pullback.fst c.left A.cover.left)

theorem liftScheme_condition {T : Over B} (z : T ⟶ liftScheme c) :
    (z.left ≫ pullback.snd c.left A.cover.left) ≫ A.space.bundle.hom =
      ((Over.map r).obj T).hom := by
  let z' : T.left ⟶ pullback c.left A.cover.left := z.left
  have hz : z' ≫ pullback.fst c.left A.cover.left = T.hom := Over.w z
  change (z' ≫ pullback.snd c.left A.cover.left) ≫ A.space.bundle.hom = T.hom ≫ r
  rw [← Over.w A.cover, ← hz, Category.assoc, Category.assoc, ← pullback.condition_assoc,
    Over.w c]
  rfl

/-- Points of the scheme of lifts are cameral lifts. -/
def liftEquiv (T : Over B) : (T ⟶ liftScheme c) ≃ LiftOver c T where
  toFun z := ⟨Over.homMk (z.left ≫ pullback.snd _ _) (liftScheme_condition c z), by
    apply Over.OverMorphism.ext
    let z' : T.left ⟶ pullback c.left A.cover.left := z.left
    have hz : z' ≫ pullback.fst c.left A.cover.left = T.hom := Over.w z
    change (z' ≫ pullback.snd _ _) ≫ A.cover.left = T.hom ≫ c.left
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hz]⟩
  invFun x := Over.homMk (pullback.lift T.hom x.val.left (by
      have := congrArg (fun g => g.left) x.property
      exact this.symm)) (pullback.lift_fst _ _ _)
  left_inv z := by
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans (Over.w z).symm
    · exact pullback.lift_snd _ _ _
  right_inv x := by
    apply Subtype.ext
    apply Over.OverMorphism.ext
    exact pullback.lift_snd _ _ _

theorem liftEquiv_naturality {U T : Over B} (m : U ⟶ T) (z : T ⟶ liftScheme c) :
    liftEquiv c U (m ≫ z) = restrictLift m (liftEquiv c T z) := by
  apply Subtype.ext
  apply Over.OverMorphism.ext
  exact Category.assoc _ _ _

/-- Cameral lifts form an étale sheaf, being represented by the scheme of lifts. -/
theorem liftPresheaf_isSheaf :
    Presheaf.IsSheaf (Scheme.etaleTopology.over B) (liftPresheaf c) := by
  rw [isSheaf_iff_isSheaf_of_type]
  have : Scheme.etaleTopology.{u}.Subcanonical :=
    .of_le Scheme.etaleTopology_le_proetaleTopology
  exact Presieve.isSheaf_of_nat_equiv (P₁ := yoneda.obj (liftScheme c))
    (fun T => liftEquiv c T) (fun _ _ m z => liftEquiv_naturality c m z)
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)

/-- Frames of the torsor over the image in `S`, together with cameral lifts. -/
def pairPresheaf : (Over B)ᵒᵖ ⥤ Type (max u v w z) :=
  ((ρ.pullback r).F ⊗ (liftPresheaf c ⋙ uliftFunctor.{v})) ⋙ uliftFunctor.{max w z}

theorem pairPresheaf_isSheaf :
    Presheaf.IsSheaf (Scheme.etaleTopology.over B) (pairPresheaf c) := by
  rw [isSheaf_iff_isSheaf_of_type]
  apply Presieve.isSheaf_comp_uliftFunctor
  rw [← isSheaf_iff_isSheaf_of_type]
  exact Sheaf.tensorProd_isSheaf _ ⟨_, (ρ.pullback r).sheaf⟩
    ⟨_, by
      rw [isSheaf_iff_isSheaf_of_type]
      apply Presieve.isSheaf_comp_uliftFunctor
      rw [← isSheaf_iff_isSheaf_of_type]
      exact liftPresheaf_isSheaf c⟩

variable {c}

/-- A pair of a frame and a lift. -/
def mkPair {T : Over B} (s : ρ.F.obj (op ((Over.map r).obj T))) (x : LiftOver c T) :
    (pairPresheaf c).obj (op T) :=
  ⟨(s, ⟨x⟩)⟩

/-- The frame of a pair. -/
def pairFrame {T : Over B} (e : (pairPresheaf c).obj (op T)) :
    ρ.F.obj (op ((Over.map r).obj T)) :=
  e.down.1

/-- The lift of a pair. -/
def pairLift {T : Over B} (e : (pairPresheaf c).obj (op T)) : LiftOver c T :=
  e.down.2.down

@[simp] theorem pairFrame_mkPair {T : Over B} (s : ρ.F.obj (op ((Over.map r).obj T)))
    (x : LiftOver c T) : pairFrame (mkPair s x) = s := rfl

@[simp] theorem pairLift_mkPair {T : Over B} (s : ρ.F.obj (op ((Over.map r).obj T)))
    (x : LiftOver c T) : pairLift (mkPair s x) = x := rfl

theorem mkPair_eta {T : Over B} (e : (pairPresheaf c).obj (op T)) :
    mkPair (pairFrame e) (pairLift e) = e := rfl

theorem pair_ext {T : Over B} {e e' : (pairPresheaf c).obj (op T)}
    (h₁ : pairFrame e = pairFrame e') (h₂ : (pairLift e).val = (pairLift e').val) : e = e' := by
  rw [← mkPair_eta e, ← mkPair_eta e', h₁, Subtype.ext h₂]

theorem pairPresheaf_map {U T : Over B} (m : U ⟶ T) (e : (pairPresheaf c).obj (op T)) :
    (pairPresheaf c).map m.op e =
      mkPair (ρ.F.map ((Over.map r).map m).op (pairFrame e)) (restrictLift m (pairLift e)) :=
  rfl

/-- Move a pair by a locally constant label: the frame by the `D`-part, and the lift by the
inverse of the Weyl part, read in the original frame. -/
def pairAct {T : Over B} (e : (pairPresheaf c).obj (op T))
    (g : LocallyConstant T.left (P.weylGroup ⋊[weylAction a] D)) :
    (pairPresheaf c).obj (op T) :=
  mkPair (ρ.act (pairFrame e) (g.map SemidirectProduct.right))
    ⟨W.action.act (W.chart (pairFrame e)
        (ConstantFinite.sectionOf (g.map fun q => q.left⁻¹))) (pairLift e).val,
      (W.act_cover _ _).trans (pairLift e).property⟩

theorem pairAct_const {T : Over B} (s : ρ.F.obj (op ((Over.map r).obj T))) (x : LiftOver c T)
    (q : P.weylGroup ⋊[weylAction a] D) :
    pairAct W (mkPair s x) (LocallyConstant.const T.left q) =
      mkPair (ρ.act s (LocallyConstant.const T.left q.right)) (W.moveLift s x q) := by
  refine pair_ext ?_ ?_
  · change ρ.act s ((LocallyConstant.const T.left q).map SemidirectProduct.right) =
      ρ.act s (LocallyConstant.const T.left q.right)
    exact congrArg (ρ.act s) (LocallyConstant.ext fun _ => rfl)
  · change W.action.act (W.chart s (ConstantFinite.sectionOf
        (LocallyConstant.const ((Over.map r).obj T).left q.left⁻¹))) x.val =
      W.action.act (W.chart s (ConstantFinite.point _ q.left⁻¹)) x.val
    rw [ConstantFinite.sectionOf_const]

theorem pairAct_one {T : Over B} (e : (pairPresheaf c).obj (op T)) : pairAct W e 1 = e := by
  apply pair_ext
  · change ρ.act (pairFrame e) 1 = pairFrame e
    exact ρ.act_one _
  · have h1 : ((1 : LocallyConstant T.left (P.weylGroup ⋊[weylAction a] D)).map
        fun q => q.left⁻¹) = 1 :=
      LocallyConstant.ext fun t => by simp
    change W.action.act (W.chart (pairFrame e) (ConstantFinite.sectionOf _)) _ = _
    rw [h1]
    have h2 := map_one (ConstantFinite.sectionMulEquiv (S := S) (G := P.weylGroup)
      (T := (Over.map r).obj T))
    rw [ConstantFinite.sectionMulEquiv_apply] at h2
    rw [h2, map_one, SchemeAction.act_one]

theorem pairAct_mul {T : Over B} (e : (pairPresheaf c).obj (op T))
    (g g' : LocallyConstant T.left (P.weylGroup ⋊[weylAction a] D)) :
    pairAct W (pairAct W e g) g' = pairAct W e (g * g') := by
  apply pair_ext
  · change ρ.act (ρ.act (pairFrame e) _) _ = ρ.act (pairFrame e) _
    rw [ρ.act_mul]
    rfl
  · change W.action.act (W.chart (ρ.act (pairFrame e) (g.map SemidirectProduct.right))
        (ConstantFinite.sectionOf (g'.map fun q => q.left⁻¹)))
        (W.action.act (W.chart (pairFrame e)
          (ConstantFinite.sectionOf (g.map fun q => q.left⁻¹))) (pairLift e).val) =
      W.action.act (W.chart (pairFrame e)
        (ConstantFinite.sectionOf ((g * g').map fun q => q.left⁻¹))) (pairLift e).val
    rw [← SchemeAction.act_mul, Weyl.chart_act_sectionOf, ← map_mul,
      ← ConstantFinite.sectionOf_mul]
    congr 3
    refine LocallyConstant.ext fun t => ?_
    simp [mul_inv_rev, map_inv]

theorem pairAct_restrict {U T : Over B} (m : U ⟶ T) (e : (pairPresheaf c).obj (op T))
    (g : LocallyConstant T.left (P.weylGroup ⋊[weylAction a] D)) :
    (pairPresheaf c).map m.op (pairAct W e g) =
      pairAct W ((pairPresheaf c).map m.op e) (g.comap m.left.base.hom) := by
  rw [pairPresheaf_map, pairPresheaf_map]
  apply pair_ext
  · exact ρ.restrict_act _ _ _
  · change (Over.map r).map m ≫ W.action.act (W.chart (pairFrame e)
        (ConstantFinite.sectionOf (g.map fun q => q.left⁻¹))) (pairLift e).val = _
    rw [SchemeAction.naturality, W.naturality, ConstantFinite.comp_sectionOf]
    rfl

variable {W}

theorem pairAct_existsUnique (hW : W.SimplyTransitive) (hc : c.left ⁻¹ᵁ A.regular = ⊤)
    {T : Over B} (e e' : (pairPresheaf c).obj (op T)) : ∃! g, pairAct W e g = e' := by
  obtain ⟨h, hh, hu⟩ := ρ.simply_transitive (pairFrame e) (pairFrame e')
  have hcT : (parameter c T).left ⁻¹ᵁ A.regular = ⊤ := A.regular_comp hc _
  let w := Weyl.division hW hcT (pairLift e) (pairLift e')
  let v := ConstantFinite.labels ((W.chart (pairFrame e)).symm w)
  let g : LocallyConstant T.left (P.weylGroup ⋊[weylAction a] D) :=
    ⟨fun t => ⟨(v t)⁻¹, h t⟩,
      v.isLocallyConstant.comp₂ h.isLocallyConstant (fun x y => (⟨x⁻¹, y⟩ : _ ⋊[weylAction a] D))⟩
  have hgr : g.map SemidirectProduct.right = h := LocallyConstant.ext fun _ => rfl
  have hgl : g.map (fun q => q.left⁻¹) = v := LocallyConstant.ext fun _ => inv_inv _
  refine ⟨g, ?_, ?_⟩
  · apply pair_ext
    · change ρ.act (pairFrame e) (g.map SemidirectProduct.right) = pairFrame e'
      rw [hgr, hh]
    · change W.action.act (W.chart (pairFrame e)
          (ConstantFinite.sectionOf (g.map fun q => q.left⁻¹))) (pairLift e).val =
        (pairLift e').val
      rw [hgl, ConstantFinite.sectionOf_labels, MulEquiv.apply_symm_apply]
      exact Weyl.division_act hW hcT _ _
  · intro g' hg'
    have hf := congrArg (fun e : (pairPresheaf c).obj (op T) => pairFrame e) hg'
    change ρ.act (pairFrame e) (g'.map SemidirectProduct.right) = pairFrame e' at hf
    have h1 : g'.map SemidirectProduct.right = h := hu _ hf
    have hl := congrArg (fun e : (pairPresheaf c).obj (op T) => (pairLift e).val) hg'
    change W.action.act (W.chart (pairFrame e)
      (ConstantFinite.sectionOf (g'.map fun q => q.left⁻¹))) (pairLift e).val =
        (pairLift e').val at hl
    have h2 : W.chart (pairFrame e) (ConstantFinite.sectionOf (g'.map fun q => q.left⁻¹)) = w :=
      (Weyl.division_eq hW hcT (pairLift e) (pairLift e') hl).symm
    have h3 : g'.map (fun q => q.left⁻¹) = v := by
      apply ConstantFinite.sectionOf_injective (S := S) (T := (Over.map r).obj T)
      exact ((W.chart (pairFrame e)).eq_symm_apply.mpr h2).trans
        (ConstantFinite.sectionOf_labels _).symm
    refine LocallyConstant.ext fun t => SemidirectProduct.ext ?_ ?_
    · have h4 : (g' t).left⁻¹ = v t := DFunLike.congr_fun h3 t
      change (g' t).left = (v t)⁻¹
      rw [← h4, inv_inv]
    · exact DFunLike.congr_fun h1 t

variable (W c) in
/-- The étale torsor of pairs of a frame and a cameral lift, under the semidirect product of
the Weyl group by the labels of the frames. It needs simple transitivity of the twisted Weyl
group on lifts, a parameter in the regular open, and an étale cover of `B` on which frames and
lifts both exist. -/
def pairTorsor (hW : W.SimplyTransitive) (hc : c.left ⁻¹ᵁ A.regular = ⊤)
    (hl : ∃ 𝒰 : Scheme.Cover.{u} (Scheme.precoverage @Etale) B, ∀ i : 𝒰.I₀,
      Nonempty (ρ.F.obj (op ((Over.map r).obj (Over.mk (𝒰.f i)))) ×
        LiftOver c (Over.mk (𝒰.f i)))) :
    EtaleRightTorsor B (P.weylGroup ⋊[weylAction a] D) where
  F := pairPresheaf c
  sheaf := pairPresheaf_isSheaf c
  act := pairAct W
  act_one := pairAct_one W
  act_mul := pairAct_mul W
  restrict_act := pairAct_restrict W
  simply_transitive := pairAct_existsUnique hW hc
  locally_nonempty := by
    obtain ⟨𝒰, h⟩ := hl
    exact ⟨𝒰, fun i => (h i).map fun p => mkPair p.1 p.2⟩

end ToralTwist

end Langlands.Ngo
