import Langlands.AlgebraicGeometry.RelativeDifferentialsBaseChangeTransport
import Langlands.AlgebraicGeometry.FreeSectionPullback
import Langlands.AlgebraicGeometry.RelativeDifferentialsAffineSectionGenerators
import Langlands.AlgebraicGeometry.RelativeDifferentialsBaseChangeIsIso
import Langlands.AlgebraicGeometry.RelativeDifferentialsOpenImmersionProof

/-! # Transport of relative differential forms along commutative squares -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.Scheme

open Langlands.Scheme.Modules

variable {X Y Z S T U : AlgebraicGeometry.Scheme.{u}}

/-- Two successive restrictions of a section of a module are one restriction. -/
lemma presheaf_map_homOfLE_map_homOfLE {X : AlgebraicGeometry.Scheme.{u}} (M : X.Modules)
    {U V W : X.Opens} (hUV : U ≤ V) (hVW : V ≤ W) (m : Γ(M, W)) :
    M.presheaf.map (homOfLE hUV).op (M.presheaf.map (homOfLE hVW).op m) =
      M.presheaf.map (homOfLE (hUV.trans hVW)).op m := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- Transport of relative one-forms on an open `W` of `Y` to relative one-forms on an
open `V ≤ g ⁻¹ᵁ W` of `X`, along a commutative square `g ≫ fY = fX ≫ b`. -/
def formTransport (g : X ⟶ Y) (b : T ⟶ S) {fX : X ⟶ T} {fY : Y ⟶ S}
    (w : g ≫ fY = fX ≫ b) {W : Y.Opens} {V : X.Opens} (h : V ≤ g ⁻¹ᵁ W) :
    Γ(relativeDifferentials fY, W) →ₛₗ[(g.appLE W V h).hom]
      Γ(relativeDifferentials fX, V) where
  toFun m := (relativeDifferentials fX).presheaf.map (homOfLE h).op
    ((relativeDifferentialsSquarePushforwardMap g b w).app W m)
  map_add' x y := by simp only [map_add]
  map_smul' r m := by
    rw [Scheme.Modules.Hom.app_smul]
    exact Scheme.Modules.map_smul _ _ _ _

lemma formTransport_apply (g : X ⟶ Y) (b : T ⟶ S) {fX : X ⟶ T} {fY : Y ⟶ S}
    (w : g ≫ fY = fX ≫ b) {W : Y.Opens} {V : X.Opens} (h : V ≤ g ⁻¹ᵁ W)
    (m : Γ(relativeDifferentials fY, W)) :
    formTransport g b w h m = (relativeDifferentials fX).presheaf.map (homOfLE h).op
      ((relativeDifferentialsSquarePushforwardMap g b w).app W m) := rfl

/-- Transport sends the differential of a function to the differential of its pullback. -/
lemma formTransport_D (g : X ⟶ Y) (b : T ⟶ S) {fX : X ⟶ T} {fY : Y ⟶ S}
    (w : g ≫ fY = fX ≫ b) {W : Y.Opens} {V : X.Opens} (h : V ≤ g ⁻¹ᵁ W) (a : Γ(Y, W)) :
    formTransport g b w h ((relativeDifferentialsDerivation fY).app W a) =
      (relativeDifferentialsDerivation fX).app V (g.appLE W V h a) := by
  rw [formTransport_apply, relativeDifferentialsSquarePushforwardMap_app_D]
  exact ((relativeDifferentialsDerivation fX).app_restrict (homOfLE h) (g.app W a)).symm

/-- Restricting a transported form is transporting to the smaller open. -/
lemma formTransport_restrict (g : X ⟶ Y) (b : T ⟶ S) {fX : X ⟶ T} {fY : Y ⟶ S}
    (w : g ≫ fY = fX ≫ b) {W : Y.Opens} {V V' : X.Opens} (h : V ≤ g ⁻¹ᵁ W)
    (hV : V' ≤ V) (m : Γ(relativeDifferentials fY, W)) :
    (relativeDifferentials fX).presheaf.map (homOfLE hV).op (formTransport g b w h m) =
      formTransport g b w (hV.trans h) m := by
  rw [formTransport_apply, formTransport_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp]
  rfl

/-- Transporting a restricted form is transporting the original form. -/
lemma formTransport_of_restrict (g : X ⟶ Y) (b : T ⟶ S) {fX : X ⟶ T} {fY : Y ⟶ S}
    (w : g ≫ fY = fX ≫ b) {W W' : Y.Opens} {V : X.Opens} (hW : W' ≤ W)
    (h : V ≤ g ⁻¹ᵁ W') (m : Γ(relativeDifferentials fY, W)) :
    formTransport g b w h ((relativeDifferentials fY).presheaf.map (homOfLE hW).op m) =
      formTransport g b w (h.trans (g.preimage_mono hW)) m := by
  rw [formTransport_apply, formTransport_apply]
  have hn := ConcreteCategory.congr_hom
    ((relativeDifferentialsSquarePushforwardMap g b w).mapPresheaf.naturality (homOfLE hW).op) m
  simp only [ConcreteCategory.comp_apply, Scheme.Modules.mapPresheaf_app] at hn
  erw [hn]
  exact presheaf_map_homOfLE_map_homOfLE (relativeDifferentials fX) h (g.preimage_mono hW) _

/-- Transport along a composite square is the composite of the transports. -/
lemma formTransport_comp (g : X ⟶ Y) (k : Y ⟶ Z) (b : U ⟶ T) (c : T ⟶ S)
    {fX : X ⟶ U} {fY : Y ⟶ T} {fZ : Z ⟶ S}
    (wg : g ≫ fY = fX ≫ b) (wk : k ≫ fZ = fY ≫ c)
    {W : Z.Opens} {W' : Y.Opens} {V : X.Opens} (hW : W' ≤ k ⁻¹ᵁ W) (hV : V ≤ g ⁻¹ᵁ W')
    (h : V ≤ (g ≫ k) ⁻¹ᵁ W) (m : Γ(relativeDifferentials fZ, W)) :
    formTransport (g ≫ k) (b ≫ c)
        (by rw [Category.assoc, wk, ← Category.assoc, wg, Category.assoc]) h m =
      formTransport g b wg hV (formTransport k c wk hW m) := by
  conv_rhs => rw [formTransport_apply k c wk hW m, formTransport_of_restrict g b wg hW hV]
  rw [formTransport_apply, formTransport_apply]
  rw [← relativeDifferentialsSquarePushforwardMap_comp g k b c wg wk]
  rfl

/-- Transport along the identity square is restriction. -/
lemma formTransport_id {fX : X ⟶ T} {W V : X.Opens} (h : V ≤ (𝟙 X) ⁻¹ᵁ W)
    (m : Γ(relativeDifferentials fX, W)) :
    formTransport (𝟙 X) (𝟙 T) (by simp) h m =
      (relativeDifferentials fX).presheaf.map (homOfLE h).op m := by
  rw [formTransport_apply]
  congr 1
  have : relativeDifferentialsSquarePushforwardMap (𝟙 X) (𝟙 T) (f' := fX) (f := fX) (by simp) =
      (Scheme.Modules.pushforwardId X).inv.app _ := by
    apply relativeDifferentials_hom_ext fX
    ext W a
    change Γ(X, W.unop) at a
    change (RelativeDerivation.postcomp (relativeDifferentialsDerivation fX) _).app W.unop a =
      (RelativeDerivation.postcomp (relativeDifferentialsDerivation fX) _).app W.unop a
    rw [RelativeDerivation.postcomp_app, RelativeDerivation.postcomp_app,
      relativeDifferentialsSquarePushforwardMap_app_D]
    rfl
  rw [this]
  rfl

/-- Transport depends only on the underlying morphisms, not on the chosen proofs. -/
lemma formTransport_congr {g g' : X ⟶ Y} {b b' : T ⟶ S} {fX : X ⟶ T} {fY : Y ⟶ S}
    (hg : g = g') (hb : b = b') (w : g ≫ fY = fX ≫ b) (w' : g' ≫ fY = fX ≫ b')
    {W : Y.Opens} {V : X.Opens} (h : V ≤ g ⁻¹ᵁ W) (h' : V ≤ g' ⁻¹ᵁ W)
    (m : Γ(relativeDifferentials fY, W)) :
    formTransport g b w h m = formTransport g' b' w' h' m := by
  subst hg hb
  rfl

/-- The canonical square map applied to a pulled-back section is the transport. -/
lemma squareMap_app_sectionPullbackLE (g : X ⟶ Y) (b : T ⟶ S) {fX : X ⟶ T} {fY : Y ⟶ S}
    (w : g ≫ fY = fX ≫ b) {W : Y.Opens} {V : X.Opens} (h : V ≤ g ⁻¹ᵁ W)
    (m : Γ(relativeDifferentials fY, W)) :
    (relativeDifferentialsSquareMap g b w).app V
        (sectionPullbackLE g (relativeDifferentials fY) h m) =
      formTransport g b w h m := by
  rw [app_sectionPullbackLE_eq_adjoint, relativeDifferentialsSquareMap_adjoint]
  rfl

section Frames

variable {I : Type u} [Fintype I]

/-- The members of a global frame are compatible with restriction. -/
lemma globalSectionBasis_restrict {M : X.Modules}
    (e : SheafOfModules.free (R := X.ringCatSheaf) I ≅ M) {U V : X.Opens} (h : V ≤ U)
    (i : I) :
    M.presheaf.map (homOfLE h).op (globalSectionBasis e U i) = globalSectionBasis e V i := by
  rw [globalSectionBasis_apply, globalSectionBasis_apply,
    ← PresheafOfModules.sections_property (SheafOfModules.freeSection i) (homOfLE h).op]
  exact (PresheafOfModules.naturality_apply e.hom.val (homOfLE h).op _).symm

/-- A global frame of `Ω_{fY}` carried to a global frame of `Ω_{fX}` along a commutative
square whose canonical comparison map is an isomorphism. -/
def transportedFrame (g : X ⟶ Y) (b : T ⟶ S) {fX : X ⟶ T} {fY : Y ⟶ S}
    (w : g ≫ fY = fX ≫ b) [IsIso (relativeDifferentialsSquareMap g b w)]
    (E : SheafOfModules.free (R := Y.ringCatSheaf) I ≅ relativeDifferentials fY) :
    SheafOfModules.free (R := X.ringCatSheaf) I ≅ relativeDifferentials fX :=
  globalFreePullbackIso g E ≪≫ asIso (relativeDifferentialsSquareMap g b w)

/-- The members of a transported frame are the transports of the members of the frame. -/
lemma globalSectionBasis_transportedFrame (g : X ⟶ Y) (b : T ⟶ S) {fX : X ⟶ T}
    {fY : Y ⟶ S} (w : g ≫ fY = fX ≫ b) [IsIso (relativeDifferentialsSquareMap g b w)]
    (E : SheafOfModules.free (R := Y.ringCatSheaf) I ≅ relativeDifferentials fY)
    {U : Y.Opens} {V : X.Opens} (h : V ≤ g ⁻¹ᵁ U) (i : I) :
    globalSectionBasis (transportedFrame g b w E) V i =
      formTransport g b w h (globalSectionBasis E U i) := by
  rw [← squareMap_app_sectionPullbackLE g b w h, sectionPullbackLE,
    sectionPullback_globalSectionBasis, globalSectionBasis_restrict,
    globalSectionBasis_apply, globalSectionBasis_apply]
  rfl

/-- The base change of a global frame of `Ω_{X/S}` to a global frame of the relative
differentials of the second projection `X ×_S T → T`. -/
def baseChangeFrame (f : X ⟶ S) (b : T ⟶ S)
    (E : SheafOfModules.free (R := X.ringCatSheaf) I ≅ relativeDifferentials f) :
    SheafOfModules.free (R := (Limits.pullback f b).ringCatSheaf) I ≅
      relativeDifferentials (Limits.pullback.snd f b) :=
  haveI : IsIso (relativeDifferentialsSquareMap (Limits.pullback.fst f b) b
      Limits.pullback.condition) := relativeDifferentialsBaseChangeIsIso S X T f b
  transportedFrame (Limits.pullback.fst f b) b Limits.pullback.condition E

/-- The members of a base-changed frame are the transports of the members of the frame
along the first projection. -/
lemma globalSectionBasis_baseChangeFrame (f : X ⟶ S) (b : T ⟶ S)
    (E : SheafOfModules.free (R := X.ringCatSheaf) I ≅ relativeDifferentials f)
    {U : X.Opens} {V : (Limits.pullback f b).Opens}
    (h : V ≤ Limits.pullback.fst f b ⁻¹ᵁ U) (i : I) :
    globalSectionBasis (baseChangeFrame f b E) V i =
      formTransport (Limits.pullback.fst f b) b Limits.pullback.condition h
        (globalSectionBasis E U i) :=
  haveI : IsIso (relativeDifferentialsSquareMap (Limits.pullback.fst f b) b
      Limits.pullback.condition) := relativeDifferentialsBaseChangeIsIso S X T f b
  globalSectionBasis_transportedFrame _ _ _ E h i

/-- The canonical comparison map of a pullback square is an isomorphism. -/
lemma relativeDifferentialsSquareMap_isIso_of_isPullback
    {X' X S' S : AlgebraicGeometry.Scheme.{u}}
    {g : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {b : S' ⟶ S} (hP : IsPullback g f' f b) :
    IsIso (relativeDifferentialsSquareMap g b hP.w) := by
  let l := hP.isoPullback.hom
  have hp : l ≫ Limits.pullback.fst f b = g := hP.isoPullback_hom_fst
  have hq : l ≫ Limits.pullback.snd f b = f' := hP.isoPullback_hom_snd
  have wl : l ≫ Limits.pullback.snd f b = f' ≫ 𝟙 S' := by rw [hq, Category.comp_id]
  have : IsIso (relativeDifferentialsSquareMap l (𝟙 S') wl) :=
    relativeDifferentialsOpenImmersionIsIso _ _ _ _ _ _ l (𝟙 S') inferInstance inferInstance wl
  have : IsIso (relativeDifferentialsSquareMap (Limits.pullback.fst f b) b
      Limits.pullback.condition) := relativeDifferentialsBaseChangeIsIso S X S' f b
  have hcomp := relativeDifferentialsSquareMap_comp l (Limits.pullback.fst f b) (𝟙 S') b wl
    Limits.pullback.condition
  have hcongr := relativeDifferentialsSquareMap_congr hp (Category.id_comp b)
    (by rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, wl, Category.assoc])
    hP.w
  have : IsIso ((Scheme.Modules.pullbackCongr hp).hom.app (relativeDifferentials f) ≫
      relativeDifferentialsSquareMap g b hP.w) := by
    rw [hcongr, ← hcomp]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((Scheme.Modules.pullbackCongr hp).hom.app (relativeDifferentials f)) _

/-- A global frame of `Ω_{X/S}` carried to a global frame of `Ω_{X'/S'}` along a pullback
square. -/
def pullbackSquareFrame {X' X S' S : AlgebraicGeometry.Scheme.{u}}
    {g : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {b : S' ⟶ S} (hP : IsPullback g f' f b)
    (E : SheafOfModules.free (R := X.ringCatSheaf) I ≅ relativeDifferentials f) :
    SheafOfModules.free (R := X'.ringCatSheaf) I ≅ relativeDifferentials f' :=
  haveI := relativeDifferentialsSquareMap_isIso_of_isPullback hP
  transportedFrame g b hP.w E

/-- The members of a frame carried along a pullback square are the transports of the
members of the frame. -/
lemma globalSectionBasis_pullbackSquareFrame {X' X S' S : AlgebraicGeometry.Scheme.{u}}
    {g : X' ⟶ X} {f' : X' ⟶ S'} {f : X ⟶ S} {b : S' ⟶ S} (hP : IsPullback g f' f b)
    (E : SheafOfModules.free (R := X.ringCatSheaf) I ≅ relativeDifferentials f)
    {U : X.Opens} {V : X'.Opens} (h : V ≤ g ⁻¹ᵁ U) (i : I) :
    globalSectionBasis (pullbackSquareFrame hP E) V i =
      formTransport g b hP.w h (globalSectionBasis E U i) :=
  haveI := relativeDifferentialsSquareMap_isIso_of_isPullback hP
  globalSectionBasis_transportedFrame _ _ _ E h i

end Frames

end Langlands.Scheme
