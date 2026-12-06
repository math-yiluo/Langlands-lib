import Langlands.Cohomology.ArtinComparison.ComplexModuleAnalytification
import Langlands.Cohomology.ArtinComparison.FiniteFreeModuleSections
import Langlands.Cohomology.ArtinComparison.PullbackOverOpens

/-! # Transport of algebraic module frames to analytic algebra frames -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace SheafOfModules

universe u

namespace Langlands.Cohomology.ArtinComparison

section Ringed

variable {X Y : TopCat.{u}} {p : X ⟶ Y} {S : Y.Sheaf RingCat.{u}} {R : X.Sheaf RingCat.{u}}
  (φ : S ⟶ (TopCat.Sheaf.pushforward RingCat p).obj R)

local notation "J(" X ")" => Opens.grothendieckTopology X
local notation "p⁻¹ᵒ" => Opens.map p
local notation "P" => SheafOfModules.pullback (F := Opens.map p) (J := J(Y)) (K := J(X)) φ
local notation "adj" => pullbackPushforwardAdjunction (F := Opens.map p) (J := J(Y)) (K := J(X)) φ

set_option backward.isDefEq.respectTransparency.types false in
/-- Transport a free trivialization on an open to the inverse image of that open. -/
def pullbackFreeOverIso {M : SheafOfModules.{u} S} {N : SheafOfModules.{u} R}
    (U : Opens Y) {I : Type u} (b : free I ≅ M.over U) (e : (P).obj M ≅ N) :
    free I ≅ N.over (p⁻¹ᵒ.obj U) :=
  (pullbackObjFreeIso (ringMapOverOpens φ U) I).symm ≪≫
    (pullback (ringMapOverOpens φ U)).mapIso b ≪≫
    (pullbackOverOpensIso φ U).symm.app M ≪≫ (overFunctor R (p⁻¹ᵒ.obj U)).mapIso e

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- The transported generators are the images of the original generators under
the adjunction transpose of the comparison. -/
theorem pullbackFreeOverIso_ι_apply {M : SheafOfModules.{u} S} {N : SheafOfModules.{u} R}
    {U W : Opens Y} {I : Type u} (b : free I ≅ M.over U) (e : (P).obj M ≅ N)
    (i : W ⟶ U) (j : I) :
    (ιFree j ≫ (pullbackFreeOverIso φ U b e).hom).val.app
        (op (Over.mk (p⁻¹ᵒ.map i))) (1 : R.obj.obj (op (p⁻¹ᵒ.obj W))) =
      ((adj).homEquiv _ _ e.hom).val.app (op W)
        ((ιFree j ≫ b.hom).val.app (op (Over.mk i)) (1 : S.obj.obj (op W))) := by
  let ψ := ringMapOverOpens φ U
  let v : unit (R.over (p⁻¹ᵒ.obj U)) ⟶ N.over (p⁻¹ᵒ.obj U) :=
    ιFree j ≫ (pullbackFreeOverIso φ U b e).hom
  let f := (pullbackOverOpensIso φ U).inv.app M ≫ e.hom.over (p⁻¹ᵒ.obj U)
  have h : pullbackObjUnitToUnit ψ ≫ v = (pullback ψ).map (ιFree j ≫ b.hom) ≫ f := by
    dsimp only [v, f, pullbackFreeOverIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom]
    rw [Functor.map_comp, Category.assoc, ← pullback_map_ιFree_comp_pullbackObjFreeIso_hom_assoc]
    simp [ψ]
  have hₐ := congrArg (fun t ↦ (pullbackPushforwardAdjunction ψ).homEquiv _ _ t) h
  rw [(pullbackPushforwardAdjunction ψ).homEquiv_naturality_right,
    pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit,
    (pullbackPushforwardAdjunction ψ).homEquiv_naturality_left] at hₐ
  have he := pullbackOverOpens_homEquiv φ U e.hom
  change (pullbackPushforwardAdjunction ψ).homEquiv _ _ f = _ at he
  rw [he] at hₐ
  have h₁ := congrArg (fun t : unit (S.over U) ⟶
    (pushforward ψ).obj (N.over (p⁻¹ᵒ.obj U)) ↦
      t.val.app (op (Over.mk i)) (1 : S.obj.obj (op W))) hₐ
  have hone : (unitToPushforwardObjUnit ψ).val.app (op (Over.mk i))
      (1 : S.obj.obj (op W)) = (1 : R.obj.obj (op (p⁻¹ᵒ.obj W))) := by
    rw [unitToPushforwardObjUnit_val_app_apply, map_one]
  change v.val.app (op (Over.mk (p⁻¹ᵒ.map i)))
      ((unitToPushforwardObjUnit ψ).val.app (op (Over.mk i)) (1 : S.obj.obj (op W))) = _ at h₁
  rw [hone] at h₁
  exact h₁

end Ringed

section BasisOnOpen

variable {X : TopCat.{u}} {S : X.Sheaf RingCat.{u}} {M : SheafOfModules.{u} S}
  {U W : Opens X} {I : Type u} [Fintype I]

private def basisOnSubopen (b : free I ≅ M.over U) (i : W ⟶ U) :
    Module.Basis I (S.obj.obj (op W)) (M.val.obj (op W)) :=
  freeSectionsBasis b (op (Over.mk i))

set_option backward.isDefEq.respectTransparency false in
private theorem basisOnSubopen_map (b : free I ≅ M.over U) (i : W ⟶ U) (j : I) :
    M.val.map i.op (basisOnSubopen b (𝟙 U) j) = basisOnSubopen b i j := by
  let k : Over.mk i ⟶ Over.mk (𝟙 U) := Over.homMk i
  have h := PresheafOfModules.naturality_apply (ιFree j ≫ b.hom).val k.op
    (1 : S.obj.obj (op U))
  have hone : (unit (S.over U)).val.map k.op (1 : S.obj.obj (op U)) =
      (1 : S.obj.obj (op W)) :=
    PresheafOfModules.unit_map_one (S.over U).obj k.op
  rw [hone] at h
  change M.val.map i.op (freeSectionsBasis b (op (Over.mk (𝟙 U))) j) =
    freeSectionsBasis b (op (Over.mk i)) j
  rw [freeSectionsBasis_apply b (op (Over.mk (𝟙 U))) j,
    freeSectionsBasis_apply b (op (Over.mk i)) j]
  exact h.symm

end BasisOnOpen

section Algebra

variable {R : Over (Spec (.of ℂ))} {A : (complexPoints R).Sheaf CommRingCat}
  {s : complexHolomorphicSheaf R ⟶ A}

/-- The frame of sections associated to a finite free trivialization of the
module underlying an analytic algebra. -/
def analyticFrameOfFree {V : Opens (complexPoints R)} {d : ℕ}
    (b : free (Fin d) ≅ (analyticAlgebraModule s).over V) :
    Fin d → A.presheaf.obj (op V) :=
  basisOnSubopen b (𝟙 V)

set_option backward.isDefEq.respectTransparency false in
theorem isAnalyticAlgebraFrame_analyticFrameOfFree {V : Opens (complexPoints R)} {d : ℕ}
    (b : free (Fin d) ≅ (analyticAlgebraModule s).over V) :
    IsAnalyticAlgebraFrame s (analyticFrameOfFree b) := by
  intro W i
  have h : analyticSectionLinearCombination s i (analyticFrameOfFree b) =
      (basisOnSubopen b i).equivFun.symm := by
    funext a
    rw [Module.Basis.equivFun_symm_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hRestrict : A.presheaf.map i.op (analyticFrameOfFree b j) =
        (basisOnSubopen b i j : A.presheaf.obj (op W)) :=
      basisOnSubopen_map b i j
    exact congrArg (fun z : A.presheaf.obj (op W) ↦ s.hom.app (op W) (a j) * z) hRestrict
  rw [h]
  exact (basisOnSubopen b i).equivFun.symm.bijective

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- Algebraizing the module underlying an analytic algebra and giving algebraic
finite free trivializations on an affine cover yields a regular frame atlas. -/
def algebraicFrameAtlas_of_analytification {F : R.left.Modules}
    (e : (complexModuleAnalytification R).obj F ≅ analyticAlgebraModule s)
    {ι : Type} (U : ι → R.left.Opens) (hAff : ∀ a, IsAffineOpen (U a))
    (hCov : ⨆ a, U a = ⊤) (d : ι → ℕ) (b : ∀ a, free (Fin (d a)) ≅ F.over (U a)) :
    AlgebraicFrameAtlas s := by
  let p := complexPointToScheme R
  let φ := complexAnalytificationRingMap R
  let bAn a := pullbackFreeOverIso φ (U a) (b a) e
  let left (a c : ι) : U a ⊓ U c ⟶ U a := homOfLE inf_le_left
  let right (a c : ι) : U a ⊓ U c ⟶ U c := homOfLE inf_le_right
  let transition (a c : ι) : Matrix (Fin (d a)) (Fin (d c)) Γ(R.left, U a ⊓ U c) :=
    fun j k ↦ (basisOnSubopen (b a) (left a c)).repr (basisOnSubopen (b c) (right a c) k) j
  refine
    { ι := ι
      opens := U
      isAffineOpen := hAff
      iSup_opens := hCov
      rank := d
      frame := fun a ↦ analyticFrameOfFree (bAn a)
      isFrame := fun a ↦ isAnalyticAlgebraFrame_analyticFrameOfFree (bAn a)
      transition := transition
      frame_eq := ?_ }
  intro a c k
  let W := U a ⊓ U c
  let g := (pullbackPushforwardAdjunction (F := Opens.map p)
    (J := Opens.grothendieckTopology R.left.toTopCat)
    (K := Opens.grothendieckTopology (complexPoints R)) φ).homEquiv _ _ e.hom
  have hImage {a₀ : ι} (i : W ⟶ U a₀) (j : Fin (d a₀)) :
      A.presheaf.map ((Opens.map p).map i).op (analyticFrameOfFree (bAn a₀) j) =
        g.val.app (op W) (basisOnSubopen (b a₀) i j) := by
    change (analyticAlgebraModule s).val.map ((Opens.map p).map i).op
      (basisOnSubopen (bAn a₀) (𝟙 _) j) = _
    rw [basisOnSubopen_map]
    change freeSectionsBasis (bAn a₀) (op (Over.mk ((Opens.map p).map i))) j =
      g.val.app (op W) (freeSectionsBasis (b a₀) (op (Over.mk i)) j)
    rw [freeSectionsBasis_apply (bAn a₀) (op (Over.mk ((Opens.map p).map i))) j,
      freeSectionsBasis_apply (b a₀) (op (Over.mk i)) j]
    exact pullbackFreeOverIso_ι_apply φ (b a₀) e i j
  change A.presheaf.map ((Opens.map p).map (right a c)).op
      (analyticFrameOfFree (bAn c) k) =
    analyticSectionLinearCombination s ((Opens.map p).map (left a c))
      (analyticFrameOfFree (bAn a)) (fun j ↦ complexAnalytification R W (transition a c j k))
  have hSum : (∑ j, transition a c j k • basisOnSubopen (b a) (left a c) j) =
      basisOnSubopen (b c) (right a c) k :=
    (basisOnSubopen (b a) (left a c)).sum_repr (basisOnSubopen (b c) (right a c) k)
  have hSumImage := congrArg (fun m : F.val.obj (op W) ↦ g.val.app (op W) m) hSum
  rw [hImage (right a c), ← hSumImage]
  unfold analyticSectionLinearCombination
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hImage (left a c)]
  exact (g.val.app (op W)).hom.map_smul (transition a c j k) (basisOnSubopen (b a) (left a c) j)

end Algebra

end Langlands.Cohomology.ArtinComparison
