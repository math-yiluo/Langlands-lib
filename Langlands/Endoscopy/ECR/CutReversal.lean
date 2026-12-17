import Langlands.Endoscopy.ECR.CutDuality
import Langlands.Representation.Aubert.JacquetCompatibilityProof
import Langlands.Representation.Geometric.OuterReversalInduction

/-! # Reversing the two Jacquet blocks in product coordinates -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear Aubert Geometric Parabolic CuspidalSupport SmoothRep OrdinarySelection
open SmoothRep.FiniteLengthGrothendieckGroup OppositeCuspidalJacquetFiltration
open scoped Classical
universe v w r

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} (T : E.TopologicalData)

/-- Transport the class along an equality of total ranks. -/
def moveRank {m n : ℕ} (h : m = n) : letI := T.topology
    GeneralLinear.FiniteLengthGrothendieckGroup.{w,v} m E.Carrier →ₗ[ℤ]
      GeneralLinear.FiniteLengthGrothendieckGroup.{w,v} n E.Carrier := by
  let := T.topology
  subst n
  exact LinearMap.id

theorem moveRank_inclusion {m n : ℕ} (h : m = n) : letI := T.topology
    ∀ x, gradedInclusion E T n (moveRank.{v,w} T h x) = gradedInclusion E T m x := by
  let := T.topology
  subst n
  intro x
  rfl

private theorem moveRank_alternating {m n : ℕ} (h : m = n) : letI := T.topology
    ∀ x, alternatingOperator E T n (moveRank.{v,w} T h x) =
      moveRank T h (alternatingOperator E T m x) := by
  let := T.topology
  subst n
  intro x
  rfl

private theorem jacquet_reversal {n : ℕ} (B : BlockShape n) : letI := T.topology
    ∀ x, normalizedJacquetK0.{v,w} E T B (alternatingOperator E T n x) =
      FiniteLengthGrothendieckGroup.pullback (outerReverseLeviEquivContinuous B E.Carrier)
        (alternatingOperatorOnLevi E T B.reverse (normalizedJacquetK0 E T B.reverse x)) := by
  let := T.topology
  intro x
  let := T.valuativeRel
  let := T.localField
  have h := LinearMap.congr_fun (jacquetCompatibility.{v,w} E T n B) x
  change normalizedJacquetK0 E T B (alternatingOperator E T n x) =
    leviTransportK0 E.Carrier B.reverse B B.reversePermutation
      (conjugatesLevi_reversePermutation E.Carrier B)
      (alternatingOperatorOnLevi E T B.reverse (normalizedJacquetK0 E T B.reverse x)) at h
  rw [leviTransportK0, leviConjugationContinuous_outerReverse_symm] at h
  exact h

private theorem moveRank_jacquet {m n : ℕ} (h : m = n) {A : BlockShape m} {B : BlockShape n}
    (hs : A.rankCast h = B) {U : Type v} [Group U] [TopologicalSpace U] : letI := T.topology
    ∀ (f : U ≃ₜ* A.Levi E.Carrier) (g : U ≃ₜ* B.Levi E.Carrier)
    (_he : ∀ x i j, HEq i j → HEq (f x i) (g x j)),
    ∀ x, FiniteLengthGrothendieckGroup.pullback g
        (alternatingOperatorOnLevi E T B (normalizedJacquetK0 E T B (moveRank.{v,w} T h x))) =
      FiniteLengthGrothendieckGroup.pullback f
        (alternatingOperatorOnLevi E T A (normalizedJacquetK0 E T A x)) := by
  let := T.topology
  subst n
  intro f g he
  change A = B at hs
  subst B
  have hfg : f = g := by
    apply ContinuousMulEquiv.ext
    intro x
    funext i
    exact eq_of_heq (he x i i HEq.rfl)
  subst g
  intro x
  rfl

variable [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {R : Type r} [AddCommGroup R] [Module ℂ R]

local notation "𝒟" => ({} : E.TopologicalData)
local notation "C" => Shahidi.twoBlocks a b ha hb
local notation "B₀" => Shahidi.twoBlocks b a hb ha

private theorem reverse_shape : (C).rankCast (Nat.add_comm a b) = (B₀).reverse := by
  unfold BlockShape.rankCast BlockShape.reverse Shahidi.twoBlocks
  congr 1
  funext i
  fin_cases i <;> rfl

set_option maxHeartbeats 600000 in
/-- Jacquet restriction of the alternating operator with the last factor selected,
expressed on the original Levi with its first factor selected. -/
theorem projection_reversal (τ : Representation ℂ (GeneralLinear a E.Carrier) R)
    (x : GeneralLinear.FiniteLengthGrothendieckGroup.{w,v} (a+b) E.Carrier) :
    rightProjection hb ha τ (normalizedJacquetK0 E 𝒟 B₀
      (moveRank 𝒟 (Nat.add_comm a b) (alternatingOperator E 𝒟 (a+b) x))) =
    leftProjection ha hb τ (alternatingOperatorOnLevi E 𝒟 C (normalizedJacquetK0 E 𝒟 C x)) := by
  rw [← moveRank_alternating, jacquet_reversal, rightProjection, leftProjection,
    LinearMap.comp_apply, LinearMap.comp_apply, ← LinearMap.comp_apply
      (FiniteLengthGrothendieckGroup.pullback (rightCoordinates (E := E) hb ha)),
    ← pullback_trans]
  apply congrArg (project τ (GeneralLinear b E.Carrier))
  refine moveRank_jacquet 𝒟 (Nat.add_comm a b) (reverse_shape ha hb)
    (Shahidi.twoBlockLeviContinuousEquiv ha hb E.Carrier).symm _ ?_ x
  intro z i j hij
  obtain rfl := eq_of_heq hij
  fin_cases i <;> rfl

end Langlands.Endoscopy.ECR.SymmetricBlocks
