import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSegmentTranslationCompactLine
import Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof

/-!
# The extremal line as a parabolic coefficient

The extremal exterior tensor line is a submodule of the restricted
finite translation coefficient. The nilradical acts trivially.
-/

open scoped TensorProduct
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.RealReductive Langlands.GroupScheme.GeneralLinear Langlands.Automorphic
open JacquetTranslation

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open private isGKModule_restrict
  from Langlands.Representation.RealReductive.InfinitesimalCharacterFiniteLengthReductionProof

variable {n p m : ℕ} (σ : Equiv.Perm (Fin n)) (hσ : Function.Involutive σ)
  (e : Fin n → ℤ) (he : ∀ i, e (σ i) = -e i) (Q : VoganThetaParabolic (glReal n))
  (hQ : ∀ X, X ∈ Q.lie ↔ (glRealPairedLieMatrix σ hσ X).BlockTriangular (OrderDual.toDual ∘ e))
  (S T : TranslationSubset n p) (hST : Disjoint S.val T.val)
  (hOrder : ∀ i j, e j ≤ e i → translationExtremalGrade S T j ≤ translationExtremalGrade S T i)

include hST hOrder in
private theorem extremalGrade_const_on_blocks :
    ∀ i j, e i = e j →
      (i ∈ S.val ↔ j ∈ S.val) ∧ (i ∈ T.val ↔ j ∈ T.val) := by
  intro i j h
  have hg := le_antisymm (hOrder j i h.le) (hOrder i j h.ge)
  have s (k : Fin n) : translationExtremalGrade S T k = 1 ↔ k ∈ S.val := by
    by_cases hS : k ∈ S.val <;> by_cases hT : k ∈ T.val <;>
      simp [translationExtremalGrade, hS, hT]
  have t (k : Fin n) : translationExtremalGrade S T k = -1 ↔ k ∈ T.val := by
    by_cases hS : k ∈ S.val
    · have hT : k ∉ T.val := fun hk => Finset.disjoint_left.mp hST hS hk
      simp [translationExtremalGrade, hS, hT]
    · simp [translationExtremalGrade, hS]
  constructor
  · rw [← s i, ← s j, hg]
  · rw [← t i, ← t j, hg]

/-- The coordinate line spanned by the extremal translation vector. -/
def realSegmentExtremalSubspace :
    Submodule ℂ (TranslationTensorIndex n p m → ℂ) :=
  ℂ ∙ translationExtremalVector m S T

private theorem extremalVector_ne_zero : translationExtremalVector m S T ≠ 0 :=
  fun h => (translationTensorBasis n p m).ne_zero _ <|
    (translationCoordinates n p m).injective (h.trans (map_zero _).symm)

/-- Scalar for the compact Levi action on the extremal line. -/
def realSegmentExtremalCompactScalar (k : Q.levi.group.maximalCompact) : ℂ :=
  let g := realTranslationMatrix σ hσ (Q.levi.compactInclusion k)
  (minorMat (g : Matrix (Fin n) (Fin n) ℂ) S S *
    minorMat (↑g⁻¹ : Matrix (Fin n) (Fin n) ℂ) T T) ^ m

/-- Infinitesimal scalar on the extremal line. -/
def realSegmentExtremalLieScalar (X : (glReal n).complexLieAlgebra) : ℂ :=
  (m : ℂ) * ((∑ i ∈ S.val, glRealPairedLieMatrix σ hσ X i i) -
    (∑ i ∈ T.val, glRealPairedLieMatrix σ hσ X i i))

local notation "F" => Q.restrictCoefficient (realTranslationTensorPair n p m σ hσ)
local notation "v₀" => translationExtremalVector m S T

include he hQ hST hOrder in
private theorem extremalVector_compact_action (k : Q.levi.group.maximalCompact) :
    (F).groupAction k v₀ = realSegmentExtremalCompactScalar (m := m) σ hσ Q S T k • v₀ :=
  realSegmentTranslationCompactLine n p m σ hσ e he Q hQ S T
    (extremalGrade_const_on_blocks e S T hST hOrder) k

include hQ hST hOrder in
private theorem extremalVector_lie_action (X : Q.lie) :
    (F).lieAction X v₀ = realSegmentExtremalLieScalar (m := m) σ hσ S T X.val • v₀ := by
  have hTri := (hQ X.val).mp X.prop
  exact realSegmentTranslationParabolicLine n p m σ hσ S T hST X.val fun i j h =>
    hOrder i j (le_of_not_gt fun hlt => h (hTri (show
      OrderDual.toDual (e j) < OrderDual.toDual (e i) from hlt)))

include he hQ hST hOrder in
private theorem extremalLine_stable :
    PlaceComponent.IsStable (F).groupAction (F).lieAction (realSegmentExtremalSubspace (m := m) S T) := by
  constructor
  · intro k x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, extremalVector_compact_action σ hσ e he Q hQ S T hST hOrder, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v₀))
  · intro X x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, extremalVector_lie_action σ hσ e Q hQ S T hST hOrder, smul_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton v₀))

/-- The actual one-dimensional submodule of the restricted translation coefficient. -/
abbrev realSegmentExtremalCoefficient : ModuleRep Q.parabolicPair where
  Space := realSegmentExtremalSubspace (m := m) S T
  groupAction := PlaceComponent.restrictCompact (extremalLine_stable (m := m) σ hσ e he Q hQ S T hST hOrder)
  lieAction := PlaceComponent.restrictLie (extremalLine_stable (m := m) σ hσ e he Q hQ S T hST hOrder)
  isGKModule := isGKModule_restrict Q.parabolicPair
    (extremalLine_stable (m := m) σ hσ e he Q hQ S T hST hOrder) (F).isGKModule

local notation "C" => realSegmentExtremalCoefficient (m := m) σ hσ e he Q hQ S T hST hOrder

theorem realSegmentExtremalCoefficient_compact_scalar (k : Q.levi.group.maximalCompact) (y : (C).Space) :
    (C).groupAction k y = realSegmentExtremalCompactScalar (m := m) σ hσ Q S T k • y := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.prop
  apply Subtype.ext
  change (F).groupAction k y.val = realSegmentExtremalCompactScalar (m := m) σ hσ Q S T k • y.val
  rw [← hc, map_smul, extremalVector_compact_action σ hσ e he Q hQ S T hST hOrder, smul_comm]

theorem realSegmentExtremalCoefficient_lie_scalar (X : Q.lie) (y : (C).Space) :
    (C).lieAction X y = realSegmentExtremalLieScalar (m := m) σ hσ S T X.val • y := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp y.prop
  apply Subtype.ext
  change (F).lieAction X y.val = realSegmentExtremalLieScalar (m := m) σ hσ S T X.val • y.val
  rw [← hc, map_smul, extremalVector_lie_action σ hσ e Q hQ S T hST hOrder, smul_comm]

/-- Trivialization using the extremal vector as a basis. -/
def realSegmentExtremalCoordinates :
    ℂ ≃ₗ[ℂ] realSegmentExtremalSubspace (m := m) S T := by
  let b : realSegmentExtremalSubspace (m := m) S T :=
    ⟨v₀, Submodule.subset_span (Set.mem_singleton v₀)⟩
  let j := (LinearMap.id : ℂ →ₗ[ℂ] ℂ).smulRight b
  refine LinearEquiv.ofBijective j ⟨?_, ?_⟩
  · intro a c h
    exact smul_left_injective ℂ (extremalVector_ne_zero (m := m) S T) (congrArg Subtype.val h)
  · intro x
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp x.prop
    exact ⟨c, Subtype.ext hc⟩

/-- The extremal coefficient has trivial nilradical action when the
Levi projection is block diagonal. -/
def RealSegmentExtremalCoefficientStatement : Prop :=
  (∀ X : Q.lie, glRealPairedLieMatrix σ hσ (Q.levi.complexInclusion (Q.projection X)) =
    blockDiagonalPart ℂ e (glRealPairedLieMatrix σ hσ X)) →
  ∀ (X : Q.lie), Q.projection X = 0 → ∀ y, (C).lieAction X y = 0

theorem realSegmentExtremalCoefficient_nil :
    RealSegmentExtremalCoefficientStatement (m := m) σ hσ e he Q hQ S T hST hOrder := by
  intro hProj X hx y
  have hD (i : Fin n) : glRealPairedLieMatrix σ hσ X.val i i = 0 := by
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) (hProj X)
    rw [hx, map_zero, map_zero, Matrix.zero_apply, blockDiagonalPart_apply, ite_eq_left rfl] at h
    exact h.symm
  rw [realSegmentExtremalCoefficient_lie_scalar, realSegmentExtremalLieScalar]
  simp [hD]

#check RealSegmentExtremalCoefficientStatement

end Langlands.NormalizedIntertwining.Archimedean
