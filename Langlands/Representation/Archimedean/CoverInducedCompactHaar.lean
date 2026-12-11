import Langlands.Representation.Archimedean.CoverInducedCompactFrechet
import Langlands.Representation.Archimedean.CompactRepresentativeDensity

/-!
# The smooth compact picture in Haar square-integrable functions

Full right derivative words commute with left translation. In the compact
picture this gives a jointly continuous compact action and a continuous
linear intertwiner into the Haar regular action.
-/

noncomputable section

open Function MeasureTheory
open Langlands.Analysis Langlands.RealReductive

namespace Langlands.Archimedean

attribute [local instance] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (P : ParabolicPair R) (hp : IsFiniteCentralCover p)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (τ : P.coverM p →* (W →L[ℂ] W))
  [CompactSpace (R.coverMaximalCompact p)]

local notation "K" => R.coverMaximalCompact p
local notation "S" => P.inducedSmooth p τ 0
local notation "V" => InducedFamilyCompactPicture p P τ
local notation "e" => coverInducedCompactRestrictionEquiv p P hp τ

/-- Take a full right derivative word on the unique zero-parameter extension
of a vector in the compact picture. -/
def inducedFamilyCompactRightWord (w : List R.lieAlgebra) : V →ₗ[ℂ] C(K, W) :=
  (coverInducedSectionRightWord p P τ 0 w).comp (e).symm.toLinearMap

theorem continuous_inducedFamilyCompactRightWord (w : List R.lieAlgebra) :
    Continuous (inducedFamilyCompactRightWord p P hp τ w) := by
  let : TopologicalSpace ↥S := coverInducedSectionTopology p P τ 0
  exact (continuous_coverInducedSectionRightWord p P τ 0 w).comp
    (coverInducedCompactRestrictionHomeomorph p P hp τ).symm.continuous

theorem continuous_inducedFamilyCompactPicture_iff {X : Type*} [TopologicalSpace X] {f : X → V} :
    Continuous f ↔ ∀ w, Continuous (fun x => inducedFamilyCompactRightWord p P hp τ w (f x)) := by
  let : TopologicalSpace ↥S := coverInducedSectionTopology p P τ 0
  let D := coverInducedCompactRestrictionHomeomorph p P hp τ
  exact D.symm.isInducing.continuous_iff.trans
    (continuous_coverInducedSectionTopology_iff p P τ (f := D.symm ∘ f))

omit [CompactSpace (R.coverMaximalCompact p)] in
theorem inducedFamilyCompactRightWord_nil_apply (u : V) (k : K) :
    inducedFamilyCompactRightWord p P hp τ [] u k = u k := by
  exact congrArg (fun v : V => v k) ((e).apply_symm_apply u)

omit [CompactSpace (R.coverMaximalCompact p)] in
private theorem coverInducedSectionRightWord_leftTranslate (a : K) (w : List R.lieAlgebra) (F : S) :
    coverInducedSectionRightWord p P τ 0 w (P.inducedSectionLeftTranslate p τ 0 (a : E) F) =
      compactLeftTranslate a⁻¹ (coverInducedSectionRightWord p P τ 0 w F) := by
  let D := R.coverOneParameter p
  have h (u : List R.lieAlgebra) (g : E) :
      iteratedRightDerivative D u (P.inducedSectionLeftTranslate p τ 0 (a : E) F).val g =
        iteratedRightDerivative D u F.val ((a : E)⁻¹ * g) := by
    induction u generalizing g with
    | nil => rfl
    | cons X u ih =>
      simp only [iteratedRightDerivative, RealReductive.rightDerivative, ih, mul_assoc]
  ext k
  exact h w k

omit [CompactSpace (R.coverMaximalCompact p)] in
/-- Left translation acts on each compact right derivative coordinate by
left translation of that coordinate. -/
theorem inducedFamilyCompactRightWord_action (a : K) (w : List R.lieAlgebra) (u : V) :
    inducedFamilyCompactRightWord p P hp τ w (inducedFamilyCompactAction p P τ a u) =
      compactLeftTranslate a⁻¹ (inducedFamilyCompactRightWord p P hp τ w u) := by
  have ha : e (P.inducedSectionLeftTranslate p τ 0 (a : E) ((e).symm u)) =
      inducedFamilyCompactAction p P τ a u := by
    apply Subtype.ext
    funext k
    exact congrArg (fun v : V => v (a⁻¹ * k)) ((e).apply_symm_apply u)
  rw [← ha]
  simpa only [inducedFamilyCompactRightWord, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply] using
    coverInducedSectionRightWord_leftTranslate p P τ a w ((e).symm u)

include hp in
/-- The compact group action is jointly continuous in the full right
derivative topology. -/
theorem continuous_inducedFamilyCompactAction :
    Continuous (fun a : K × V => inducedFamilyCompactAction p P τ a.1 a.2) := by
  apply (continuous_inducedFamilyCompactPicture_iff p P hp τ).mpr
  intro w
  simp only [inducedFamilyCompactRightWord_action]
  exact continuous_compactLeftTranslate.comp (continuous_fst.inv.prodMk
    ((continuous_inducedFamilyCompactRightWord p P hp τ w).comp continuous_snd))

include hp in
theorem continuousSMul_inducedFamilyCompactPicture : ContinuousSMul ℂ V := by
  constructor
  apply (continuous_inducedFamilyCompactPicture_iff p P hp τ).mpr
  intro w
  simp only [map_smul]
  exact continuous_fst.smul
    ((continuous_inducedFamilyCompactRightWord p P hp τ w).comp continuous_snd)

/-- The compact representation by continuous linear maps. -/
def inducedFamilyCompactContinuousAction : K →* (V →L[ℂ] V) where
  toFun k := ⟨inducedFamilyCompactAction p P τ k,
    (continuous_inducedFamilyCompactAction p P hp τ).comp (continuous_const.prodMk continuous_id)⟩
  map_one' := ContinuousLinearMap.ext fun v => by
    change inducedFamilyCompactAction p P τ 1 v = v
    rw [map_one]
    rfl
  map_mul' k l := ContinuousLinearMap.ext fun v => by
    change inducedFamilyCompactAction p P τ (k * l) v =
      (inducedFamilyCompactAction p P τ k * inducedFamilyCompactAction p P τ l) v
    rw [map_mul]

variable [MeasurableSpace (R.coverMaximalCompact p)] [BorelSpace (R.coverMaximalCompact p)]
  [SecondCountableTopology (R.coverMaximalCompact p)]
  (μ : Measure (R.coverMaximalCompact p)) [μ.IsHaarMeasure]

/-- The underlying function in the compact picture as a Haar `L²` class. -/
def inducedFamilyCompactToLp : V →L[ℂ] Lp W 2 μ :=
  (ContinuousMap.toLp 2 μ ℂ).comp
    ⟨inducedFamilyCompactRightWord p P hp τ [], continuous_inducedFamilyCompactRightWord p P hp τ []⟩

/-- Distinct compact picture vectors give distinct Haar classes. -/
theorem inducedFamilyCompactToLp_injective : Injective (inducedFamilyCompactToLp p P hp τ μ) := by
  intro u v huv
  have eq := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ huv
  apply Subtype.ext
  funext k
  change u k = v k
  simpa only [inducedFamilyCompactRightWord_nil_apply] using congrArg (fun f : C(K, W) => f k) eq

/-- The smooth compact picture maps equivariantly to the left regular action. -/
theorem inducedFamilyCompactToLp_action (a : K) (u : V) :
    inducedFamilyCompactToLp p P hp τ μ (inducedFamilyCompactAction p P τ a u) =
      compactLeftRegular μ a (inducedFamilyCompactToLp p P hp τ μ u) := by
  change ContinuousMap.toLp 2 μ ℂ (inducedFamilyCompactRightWord p P hp τ []
    (inducedFamilyCompactAction p P τ a u)) = _
  rw [inducedFamilyCompactRightWord_action]
  exact (compactLeftRegular_toLp μ a (inducedFamilyCompactRightWord p P hp τ [] u)).symm

end Langlands.Archimedean
