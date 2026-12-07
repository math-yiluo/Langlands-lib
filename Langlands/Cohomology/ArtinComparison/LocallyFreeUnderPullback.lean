import Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeModules
import Mathlib.CategoryTheory.Sites.LocalProperties

/-! # Inverse image of finite locally free sheaves on ringed spaces -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace SheafOfModules

namespace Langlands.Cohomology.ArtinComparison

variable {X Y : TopCat.{0}} {p : X ⟶ Y} {S : Y.Sheaf RingCat.{0}} {R : X.Sheaf RingCat.{0}}
  (φ : S ⟶ (TopCat.Sheaf.pushforward RingCat p).obj R)

local notation "J(" X ")" => Opens.grothendieckTopology X
local notation "L" => SheafOfModules.pullback (F := Opens.map p) (J := J(Y)) (K := J(X)) φ
local notation "adj" =>
  SheafOfModules.pullbackPushforwardAdjunction (F := Opens.map p) (J := J(Y)) (K := J(X)) φ

set_option backward.isDefEq.respectTransparency.types false in
/-- The inverse image of a finite locally free module is finite locally free. -/
theorem IsFiniteLocallyFreeModule.pullback {M : SheafOfModules.{0} S}
    (hM : IsFiniteLocallyFreeModule M) : IsFiniteLocallyFreeModule ((L).obj M) := by
  intro x
  obtain ⟨U, hx, d, ⟨b⟩⟩ := hM (p x)
  exact ⟨(Opens.map p).obj U, hx, d, ⟨pullbackFreeOverIso φ U b (Iso.refl _)⟩⟩

private theorem isIso_freeUnit {C D : Type} [Category C] [Category D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
    {S' : Sheaf J RingCat.{0}} {R' : Sheaf K RingCat.{0}}
    [Functor.IsContinuous F J K] [F.Final]
    [HasSheafify J AddCommGrpCat.{0}] [HasSheafify K AddCommGrpCat.{0}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{0}] [K.WEqualsLocallyBijective AddCommGrpCat.{0}]
    (ψ : S' ⟶ (F.sheafPushforwardContinuous RingCat J K).obj R')
    [(pushforward.{0} ψ).IsRightAdjoint] [IsIso (unitToPushforwardObjUnit ψ)] (d : ℕ) :
    IsIso ((pullbackPushforwardAdjunction ψ).unit.app (free (Fin d))) := by
  let G := pushforward.{0} ψ
  let a := pullbackPushforwardAdjunction.{0} ψ
  let additive : G.Additive := ⟨by intros; ext; rfl⟩
  have h := pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit ψ
  rw [Adjunction.homEquiv_unit] at h
  have scalarUnit : IsIso (a.unit.app (unit S')) := IsIso.of_isIso_fac_right h
  let copies := Discrete.functor (fun _ : Fin d ↦ unit S')
  have isoCopies : IsIso (Functor.whiskerLeft copies a.unit) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro i
    exact scalarUnit
  exact isIso_app_coconePt_of_preservesColimit copies a.unit _
    (isColimitFreeCofan (R := S') (Fin d))

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- If the scalar map identifies the structure sheaf with its direct image, the
pullback–direct image unit is an isomorphism on finite locally free modules. -/
theorem IsFiniteLocallyFreeModule.isIso_pullbackUnit {M : SheafOfModules.{0} S}
    (hM : IsFiniteLocallyFreeModule M)
    [IsIso (unitToPushforwardObjUnit (F := Opens.map p) (J := J(Y)) (K := J(X)) φ)] :
    IsIso ((adj).unit.app M) := by
  have hex := fun y => hM y
  choose U hx d hb using hex
  have hU : (J(Y)).CoversTop U := (Opens.coversTop_iff (Y : Type) U).mpr <| by
    apply top_unique
    intro x _
    exact Opens.mem_iSup.mpr ⟨x, hx x⟩
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf S)]
  refine Sheaf.isIso_of_coversTop hU (fun x ↦ ?_)
  let V := U x
  have hlocal : IsIso (((adj).unit.app M).over V) := by
    let ψ := ringMapOverOpens φ V
    let a := pullbackPushforwardAdjunction.{0} ψ
    let scalarIso : IsIso (unitToPushforwardObjUnit ψ) := by
      change IsIso ((overFunctor S V).map (unitToPushforwardObjUnit φ))
      infer_instance
    have freeIso := isIso_freeUnit ψ (d x)
    let b := (hb x).some
    have localUnitIso : IsIso (a.unit.app (M.over V)) :=
      IsIso.of_isIso_fac_left (a.unit.naturality b.hom)
    let T := (Opens.map p).obj V
    let N : SheafOfModules.{0} R := (L).obj M
    have hid : Hom.over (𝟙 N) T = 𝟙 (N.over T) := (overFunctor R T).map_id N
    have h := pullbackOverOpens_homEquiv φ V (𝟙 N)
    erw [hid, Category.comp_id, (adj).homEquiv_id M, Adjunction.homEquiv_unit] at h
    rw [← h]
    infer_instance
  change IsIso ((SheafOfModules.toSheaf (S.over V)).map (((adj).unit.app M).over V))
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- The unit of inverse and direct image on a finite locally free module,
as an isomorphism when the scalar comparison is an isomorphism. -/
def IsFiniteLocallyFreeModule.pullbackUnitIso {M : SheafOfModules.{0} S}
    (hM : IsFiniteLocallyFreeModule M)
    [IsIso (unitToPushforwardObjUnit (F := Opens.map p) (J := J(Y)) (K := J(X)) φ)] :
    M ≅ (pushforward.{0} φ).obj ((L).obj M) := by
  have : IsIso ((adj).unit.app M) := hM.isIso_pullbackUnit φ
  exact asIso ((adj).unit.app M)

end Langlands.Cohomology.ArtinComparison
