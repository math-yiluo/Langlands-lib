import Langlands.Representation.Archimedean.RealSmoothCompactFiniteLifting
import Langlands.Representation.Archimedean.RealSmoothGKModule
import Langlands.Representation.Archimedean.SmoothUnitsIntertwinerLie

/-! # Compact-finite restriction of a real smooth equivariant map -/

noncomputable section

open scoped Matrix.Norms.Operator TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.RealSmoothCompactFiniteMap

open DerivativeSmoothVectors

universe uE uF

variable {n : ℕ} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]

local notation "I" => matrixModel ℝ n
local notation "K" => Matrix.unitaryGroup (Fin n) ℝ
local notation:max "D" R:max => DerivativeSmoothVectors I R
local notation:max "V" R:max => smoothKFinite ℝ n R

variable {R : Langlands.GeneralLinear n ℝ →* (E →L[ℂ] E)}
  {S : Langlands.GeneralLinear n ℝ →* (F →L[ℂ] F)}
variable (T : DerivativeSmoothVectors (matrixModel ℝ n) R →L[ℂ]
  DerivativeSmoothVectors (matrixModel ℝ n) S)
variable (hT : ∀ (k : Matrix.unitaryGroup (Fin n) ℝ) (x : DerivativeSmoothVectors (matrixModel ℝ n) R),
  T (DerivativeSmoothVectors.representation (matrixModel ℝ n) R (Unitary.toUnits k) x) =
    DerivativeSmoothVectors.representation (matrixModel ℝ n) S (Unitary.toUnits k) (T x))

private def compactIntertwiner :
    Representation.IntertwiningMap ((representation I R).comp Unitary.toUnits)
      ((representation I S).comp Unitary.toUnits) :=
  LinearMap.intertwiningMap_of_isIntertwiningMap _ _ T.toLinearMap hT

/-- Restrict a compact-equivariant smooth map to its compact-finite vectors. -/
def compactFiniteMap : V R →ₗ[ℂ] V S :=
  (T.toLinearMap.comp (V R).subtype).codRestrict (V S) fun x => by
    change FiniteVectors.IsFiniteVector ((representation I S).comp Unitary.toUnits) (T x)
    exact x.2.map (compactIntertwiner T hT)

@[simp]
theorem compactFiniteMap_val (x : V R) : ((compactFiniteMap T hT x : V S) : D S) = T x := rfl

theorem injective_compactFiniteMap (hi : Function.Injective T) :
    Function.Injective (compactFiniteMap T hT) := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))

include hT in
theorem mem_compactFinite_iff_of_injective (hi : Function.Injective T) (x : D R) :
    T x ∈ V S ↔ x ∈ V R := FiniteVectors.isFiniteVector_map_iff (compactIntertwiner T hT) hi x

theorem ker_compactFiniteMap : (compactFiniteMap T hT).ker = T.toLinearMap.ker.comap (V R).subtype := by
  ext x
  change compactFiniteMap T hT x = 0 ↔ T x = 0
  exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩

theorem compactFiniteMap_compact (k : K) (x : V R) :
    compactFiniteMap T hT (smoothKFiniteRepresentation ℝ n R k x) =
      smoothKFiniteRepresentation ℝ n S k (compactFiniteMap T hT x) := Subtype.ext (hT k x)

variable (hR : IsContinuousRepresentation R) (hS : IsContinuousRepresentation S)

include hS in
/-- The compact-finite restriction also intertwines the Lie actions when the
continuous map intertwines the full group. -/
theorem isSmoothGKIntertwiner_compactFiniteMap
    (hG : ∀ g x, T (representation I R g x) = representation I S g (T x)) :
    IsSmoothGKIntertwiner ℝ n S (smoothKFiniteRepresentation ℝ n R) (RealSmoothGK.lieAction n R hR)
      ((V S).subtype.comp (compactFiniteMap T hT)) := by
  refine ⟨fun k x => hT k x, fun X x => ?_⟩
  change T ((RealSmoothGK.lieAction n R hR (1 ⊗ₜ X) x : V R) : D R) = operator I S X (T x)
  rw [RealSmoothGK.lieAction_one_tmul]
  exact smoothUnitsIntertwinerLie (Matrix (Fin n) (Fin n) ℝ) E F R S hR hS T hG X x

variable [hE : CompleteSpace E] [hF : CompleteSpace F]

/-- Surjectivity of the smooth map gives surjectivity on compact-finite vectors
by compact averaging. -/
def RealSmoothCompactFiniteMapStatement
    {n : ℕ} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] {F : Type uF}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {R : Langlands.GeneralLinear n ℝ →* (E →L[ℂ] E)}
    {S : Langlands.GeneralLinear n ℝ →* (F →L[ℂ] F)}
    (T : DerivativeSmoothVectors (matrixModel ℝ n) R →L[ℂ] DerivativeSmoothVectors (matrixModel ℝ n) S)
    (hT : ∀ (k : Matrix.unitaryGroup (Fin n) ℝ) (x : DerivativeSmoothVectors (matrixModel ℝ n) R), T (DerivativeSmoothVectors.representation (matrixModel ℝ n) R (Unitary.toUnits k) x) = DerivativeSmoothVectors.representation (matrixModel ℝ n) S (Unitary.toUnits k) (T x))
    [hE : CompleteSpace E] [hF : CompleteSpace F] : Prop :=
  Function.Surjective T → Function.Surjective (compactFiniteMap T hT)

include hE hF hR hS in
theorem realSmoothCompactFiniteMap : RealSmoothCompactFiniteMapStatement T hT := by
  intro hs v
  obtain ⟨x, hx, he⟩ := realSmoothCompactFiniteLifting n E F R S T hR hS hs hT v v.property
  exact ⟨⟨x, hx⟩, Subtype.ext he⟩

end Langlands.Archimedean.RealSmoothCompactFiniteMap
