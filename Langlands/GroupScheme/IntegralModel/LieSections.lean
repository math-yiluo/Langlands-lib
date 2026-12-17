import Langlands.GroupScheme.IntegralModel.HenselianReduction
import Langlands.GroupScheme.Lie.RelativeVectorBaseChangeProof

/-! # Integral sections of the relative Lie scheme -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

open Langlands.GroupScheme.Lie
universe u

section Restrict

variable {S T : Scheme.{u}} (b : T ⟶ S) {Z : Over S} {H : GroupScheme S}

private def projection : (Over.map b).obj (Over.mk (𝟙 T)) ⟶ Over.mk (𝟙 S) :=
  Over.homMk b (by simp)

private def restrictSection (x : Over.mk (𝟙 S) ⟶ Z) :
    Over.mk (𝟙 T) ⟶ (Over.pullback b).obj Z :=
  (Over.mapPullbackAdj b).homEquiv _ _ (projection b ≫ x)

private theorem restrictSection_act (a : SchemeAction H Z)
    (g : Over.mk (𝟙 S) ⟶ H.X) (x : Over.mk (𝟙 S) ⟶ Z) :
    restrictSection b (a.act g x) =
      (pullAction b a).act (baseChangeSectionHom b H g) (restrictSection b x) := by
  have h : baseChangePointsEquiv b H (Over.mk (𝟙 T)) (baseChangeSectionHom b H g) =
      projection b ≫ g := by
    apply Over.OverMorphism.ext
    rw [baseChangePointsEquiv_left]
    exact baseChangeSectionHom_fst b H g
  apply ((Over.mapPullbackAdj b).homEquiv _ _).symm.injective
  rw [pullAction_apply, h]
  simp only [restrictSection, Equiv.symm_apply_apply, a.naturality]

end Restrict

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)
  (V : RelativeVector M.group) (W : RelativeVector G)

local notation "b" => Spec.algebraMap R K
local notation "𝟙R" => 𝟙 (Spec (CommRingCat.of R))
local notation "𝟙K" => 𝟙 (Spec (CommRingCat.of K))

private def genericVector : RelativeVector M.genericFibre :=
  (relativeVectorBaseChange.2.1 b V).1.some

private def pullIso : (genericVector M V).X ≅ (Over.pullback b).obj V.X :=
  ((relativeVectorBaseChange.2.1 b V).2 (genericVector M V)).choose

private def genericVectorIso : (genericVector M V).X ≅ W.X :=
  (relativeVectorBaseChange.1 M.genericIso (genericVector M V) W).choose

/-- Identify the generic fibre of the integral Lie scheme with the Lie scheme of
`G` by base change and the generic isomorphism of the model. -/
def lieGenericIso : (Over.pullback b).obj V.X ≅ W.X :=
  (pullIso M V).symm ≪≫ genericVectorIso M V W

theorem lieGenericIso_act {T : Over (Spec (CommRingCat.of K))}
    (g : T ⟶ M.genericFibre.X) (x : T ⟶ (Over.pullback b).obj V.X) :
    (pullAction b V.adjointAction).act g x ≫ (lieGenericIso M V W).hom =
      W.adjointAction.act (g ≫ M.genericIso.hom.hom.hom) (x ≫ (lieGenericIso M V W).hom) := by
  let U := genericVector M V
  have hp : PullEquivariant b V.adjointAction U.adjointAction (pullIso M V) :=
    ((relativeVectorBaseChange.2.1 b V).2 U).choose_spec.2.2
  have hx := hp T g (x ≫ (pullIso M V).inv)
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hx
  change _ ≫ (pullIso M V).inv ≫ (genericVectorIso M V W).hom = _
  rw [← hx, Category.assoc, Iso.hom_inv_id_assoc]
  exact (relativeVectorBaseChange.1 M.genericIso U W).choose_spec.2.2 T g _ |>.trans (by
    rw [Category.assoc]; rfl)

/-- Restrict a Lie section to the fraction field and apply the generic identification. -/
def liePointMap (x : Over.mk 𝟙R ⟶ V.X) : Over.mk 𝟙K ⟶ W.X :=
  restrictSection b x ≫ (lieGenericIso M V W).hom

theorem liePointMap_injective : Function.Injective (liePointMap M V W) := by
  intro x y he
  have hp := (cancel_mono (lieGenericIso M V W).hom).mp he
  have hxy := ((Over.mapPullbackAdj b).homEquiv _ _).injective hp
  have : IsDominant b := isDominant_specAlgebraMap
  have : IsReduced (Over.mk 𝟙R).left := inferInstanceAs (IsReduced (Spec (CommRingCat.of R)))
  have := V.affine
  apply Over.OverMorphism.ext
  exact ext_of_isDominant_of_isSeparated V.X.hom ((Over.w x).trans (Over.w y).symm) b
    (congrArg (fun z => z.left) hxy)

theorem liePointMap_act (g : M.integralSections) (x : Over.mk 𝟙R ⟶ V.X) :
    liePointMap M V W (V.adjointAction.act g x) =
      W.adjointAction.act (M.integralPointMap g) (liePointMap M V W x) := by
  unfold liePointMap
  rw [restrictSection_act, lieGenericIso_act]
  rfl

/-- The subset of the generic Lie algebra cut out by this model. -/
def integralLiePoints : Set (Over.mk 𝟙K ⟶ W.X) := Set.range (liePointMap M V W)

theorem act_mem_integralLiePoints {g : rationalPoints G} (hg : g ∈ M.integralPoints)
    {x : Over.mk 𝟙K ⟶ W.X} (hx : x ∈ integralLiePoints M V W) :
    W.adjointAction.act g x ∈ integralLiePoints M V W := by
  obtain ⟨g, rfl⟩ := hg
  obtain ⟨x, rfl⟩ := hx
  exact ⟨_, liePointMap_act M V W g x⟩

/-- The characteristic function of the integral Lie algebra is invariant under
conjugation by the integral subgroup. -/
theorem act_mem_integralLiePoints_iff {g : rationalPoints G} (hg : g ∈ M.integralPoints)
    (x : Over.mk 𝟙K ⟶ W.X) :
    W.adjointAction.act g x ∈ integralLiePoints M V W ↔ x ∈ integralLiePoints M V W := by
  refine ⟨fun hx => ?_, act_mem_integralLiePoints M V W hg⟩
  have hi := act_mem_integralLiePoints M V W (M.integralPoints.inv_mem hg) hx
  rwa [← SchemeAction.act_mul, inv_mul_cancel, SchemeAction.act_one] at hi

end Langlands.GroupScheme.IntegralModel
