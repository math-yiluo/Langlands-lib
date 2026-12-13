import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationHighestLayer
import Langlands.Representation.Archimedean.GKModuleIndependentFamilyFinite

/-!
# Layers of the finite translation coefficient

An integral height layer has the coordinates of precisely that height.
The parabolic action on the layer kills the nilradical, and its diagonal
weights are read off from the surviving exterior tensor coordinates.
-/

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open JacquetTranslation

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open private isGKModule_restrict
  from Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof
open private translationDiagonal_coordinate
  from Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationParabolicLine

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n p m : ℕ} (e : Fin n → ℤ)

local notation "I" => TranslationTensorIndex n p m
local notation "V" => (TranslationTensorIndex n p m → ℂ)
local notation "H" => (realSegmentTranslationHeightAtLeast (p := p) (m := m) e)

/-- The next filtration subspace, viewed inside the current one. -/
def realSegmentTranslationNextHeight (r : ℤ) : Submodule ℂ (H (r : ℝ)) :=
  (H ((r : ℝ) + 1)).comap (H (r : ℝ)).subtype

local notation "S" => realSegmentTranslationNextHeight (p := p) (m := m) e
local notation "J" => (fun r : ℤ => {v : I // realSegmentTranslationHeight e v = (r : ℝ)})

private def heightCoordinateRestriction (r : ℤ) : H (r : ℝ) →ₗ[ℂ] (J r → ℂ) where
  toFun x v := x.val v.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem heightCoordinateRestriction_ker (r : ℤ) :
    LinearMap.ker (heightCoordinateRestriction (p := p) (m := m) e r) = S r := by
  ext x
  change (heightCoordinateRestriction e r x = 0) ↔
    ∀ v, realSegmentTranslationHeight e v < (r : ℝ) + 1 → x.val v = 0
  constructor
  · intro hx v hv
    by_cases h : realSegmentTranslationHeight e v < (r : ℝ)
    · exact x.prop v h
    have heq : realSegmentTranslationHeight e v = (r : ℝ) := by
      have hlow := le_of_not_gt h
      rw [realSegmentTranslationHeight_intCast e v] at hlow hv ⊢
      have hi : r ≤ ∑ j, ((∑ i ∈ (v j).1.val, e i) - ∑ i ∈ (v j).2.val, e i) := by
        exact_mod_cast hlow
      have hj : (∑ j, ((∑ i ∈ (v j).1.val, e i) - ∑ i ∈ (v j).2.val, e i)) < r + 1 := by
        exact_mod_cast hv
      exact_mod_cast (show (∑ j, ((∑ i ∈ (v j).1.val, e i) - ∑ i ∈ (v j).2.val, e i)) = r by
        omega)
    exact congrFun hx ⟨v, heq⟩
  · intro hx
    ext v
    exact hx v.val (by rw [v.prop]; linarith)

private theorem heightCoordinateRestriction_surjective (r : ℤ) :
    Function.Surjective (heightCoordinateRestriction (p := p) (m := m) e r) := by
  classical
  intro f
  let x : V := fun v => if h : realSegmentTranslationHeight e v = (r : ℝ) then f ⟨v, h⟩ else 0
  have hx : x ∈ H (r : ℝ) := fun v hv => dite_eq_right hv.ne
  refine ⟨⟨x, hx⟩, ?_⟩
  ext v
  change x v.val = f v
  exact dite_eq_left v.prop

/-- Restriction to coordinates of height `r` identifies the associated quotient. -/
def realSegmentTranslationLayerCoordinates (r : ℤ) :
    (H (r : ℝ) ⧸ S r) ≃ₗ[ℂ] (J r → ℂ) :=
  (Submodule.quotEquivOfEq _ _ (heightCoordinateRestriction_ker (p := p) (m := m) e r).symm).trans
    ((heightCoordinateRestriction e r).quotKerEquivOfSurjective
      (heightCoordinateRestriction_surjective e r))

@[simp] theorem realSegmentTranslationLayerCoordinates_mk (r : ℤ)
    (x : H (r : ℝ)) (v : J r) :
    realSegmentTranslationLayerCoordinates e r (Submodule.Quotient.mk x) v = x.val v.val := rfl

variable (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (he : ∀ i, e (σ i) = -e i) (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (hProjection : ∀ X : Q.lie,
    glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
      blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X.val))

local notation "F" => Q.restrictCoefficient (realTranslationTensorPair n p m σ hσ)
local notation "filtration" => realSegmentTranslationFiltration (p := p) (m := m)
  σ hσ e he Q hQ hProjection

private abbrev heightModule (r : ℝ) : ModuleRep Q.parabolicPair where
  Space := H r
  groupAction := PlaceComponent.restrictCompact (filtration r).1
  lieAction := PlaceComponent.restrictLie (filtration r).1
  isGKModule := isGKModule_restrict Q.parabolicPair (filtration r).1 (F).isGKModule

local notation "A" => heightModule (p := p) (m := m) e σ hσ he Q hQ hProjection

include he hQ hProjection in
private theorem nextHeight_stable (r : ℤ) :
    PlaceComponent.IsStable (A (r : ℝ)).groupAction (A (r : ℝ)).lieAction (S r) := by
  constructor
  · intro k x hx
    exact ((filtration ((r : ℝ) + 1)).1).1 k x.val hx
  · intro X x hx
    exact ((filtration ((r : ℝ) + 1)).1).2 X x.val hx

/-- A successive quotient of the actual restricted parabolic module. -/
abbrev realSegmentTranslationLayerModule (r : ℤ) : ModuleRep Q.parabolicPair where
  Space := H (r : ℝ) ⧸ S r
  groupAction := (A (r : ℝ)).groupAction.quotient (S r)
    (nextHeight_stable e σ hσ he Q hQ hProjection r).1
  lieAction := quotientLieAction (A (r : ℝ)).lieAction (S r)
    (nextHeight_stable e σ hσ he Q hQ hProjection r).2
  isGKModule := isGKModule_quotient Q.parabolicPair (A (r : ℝ)).isGKModule (S r)
    (nextHeight_stable e σ hσ he Q hQ hProjection r).1
    (nextHeight_stable e σ hσ he Q hQ hProjection r).2

local notation "L" => realSegmentTranslationLayerModule (p := p) (m := m) e σ hσ he Q hQ hProjection

/-- The diagonal Lie element, considered as a vector in the parabolic. -/
def realSegmentTranslationParabolicDiagonal (z : Fin n → ℂ) : Q.lie :=
  ⟨translationDiagonalLie σ hσ z, (hQ _).mpr (by
    change (glRealPairedLieMatrix σ hσ ((glRealPairedLieMatrix σ hσ).symm
      (Matrix.diagonal z))).BlockTriangular _
    rw [LieEquiv.apply_symm_apply]
    exact Matrix.blockTriangular_diagonal _)⟩

local notation "d" => realSegmentTranslationParabolicDiagonal e σ hσ Q hQ

/-- The nilradical has zero action, and every diagonal acts by the coordinate weights. -/
def RealSegmentTranslationLayerStatement : Prop :=
  ∀ r : ℤ,
    (∀ X : Q.lie, Q.projection X = 0 → ∀ x : (L r).Space, (L r).lieAction X x = 0) ∧
    ∀ (z : Fin n → ℂ) (x : (L r).Space) (v : J r),
      realSegmentTranslationLayerCoordinates e r ((L r).lieAction (d z) x) v =
        translationWeightForm v.val z * realSegmentTranslationLayerCoordinates e r x v

theorem realSegmentTranslationLayer :
    RealSegmentTranslationLayerStatement (p := p) (m := m) e σ hσ he Q hQ hProjection := by
  intro r
  constructor
  · intro X hX x
    obtain ⟨y, rfl⟩ := (S r).mkQ_surjective x
    change Submodule.Quotient.mk ((A (r : ℝ)).lieAction X y) = 0
    exact (Submodule.Quotient.mk_eq_zero (S r)).mpr ((filtration (r : ℝ)).2 X hX y.val y.prop)
  · intro z x v
    obtain ⟨y, rfl⟩ := (S r).mkQ_surjective x
    change realSegmentTranslationLayerCoordinates e r
        (Submodule.Quotient.mk ((A (r : ℝ)).lieAction (d z) y)) v =
      translationWeightForm v.val z * realSegmentTranslationLayerCoordinates e r
        (Submodule.Quotient.mk y) v
    rw [realSegmentTranslationLayerCoordinates_mk, realSegmentTranslationLayerCoordinates_mk]
    exact translationDiagonal_coordinate σ hσ z y.val v.val

include he hQ hProjection in
theorem realSegmentTranslationLayer_exists_weight (r : ℤ) (w : (Fin n → ℂ) →ₗ[ℂ] ℂ)
    {x : (L r).Space} (hx : x ≠ 0)
    (hWeight : ∀ z, (L r).lieAction (d z) x = w z • x) :
    ∃ v : J r, translationWeightForm v.val = w := by
  classical
  let f := realSegmentTranslationLayerCoordinates (p := p) (m := m) e r
  have hf : f x ≠ 0 := fun h => hx (f.injective (h.trans (map_zero f).symm))
  have hv : ∃ v, f x v ≠ 0 := by
    by_contra! h
    exact hf (funext h)
  obtain ⟨v, hv⟩ := hv
  refine ⟨v, LinearMap.ext fun z => ?_⟩
  have h := (realSegmentTranslationLayer (p := p) (m := m) e σ hσ he Q hQ hProjection r).2 z x v
  rw [hWeight z, map_smul] at h
  exact mul_right_cancel₀ hv h.symm

end Langlands.NormalizedIntertwining.Archimedean
