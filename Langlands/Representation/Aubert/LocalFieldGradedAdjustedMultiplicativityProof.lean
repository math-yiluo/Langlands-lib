import Langlands.Representation.Aubert.LocalFieldGradedAdjustedMultiplicativityStatement
import Langlands.Representation.Aubert.General.LocalFieldBinaryRefinedAlternating
import Langlands.Representation.Aubert.LocalFieldGradedAssociativeUnitProof
import Langlands.Representation.Aubert.LocalFieldSupportSignLawsProof
import Langlands.Representation.Aubert.LocalFieldBinaryProductExactLengthProof

/-! Actual unital multiplicativity of the adjusted matrix Aubert operator. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

open scoped DirectSum

namespace Langlands.Aubert.LocalFieldGraded

open General.RationalPointFamily.GL
open AllFieldBZ (LocalFieldPackage)

universe u v

section Unadjusted

variable {K : LocalFieldPackage.{u}} (T : K.TopologicalData)
  (h : ∀ n, LocalFieldMatrixParabolicExactLength.{u, v} T n)

private def gradedUnadjustedOperator :
    GradedGrothendieckGroup.{u, max (u + 1) v} T →ₗ[ℤ]
      GradedGrothendieckGroup.{u, max (u + 1) v} T :=
  letI := T.topology
  DirectSum.toModule ℤ ℕ (GradedGrothendieckGroup.{u, max (u + 1) v} T)
    (fun n => (inclusion.{u, max (u + 1) v} T n).comp
      (localFieldMatrixAlternatingOperator.{u, v} T n (h n)))

private theorem gradedUnadjusted_inclusion (n : ℕ) :
    letI := T.topology
    ∀ x : GeneralLinear.FiniteLengthGrothendieckGroup.{max (u + 1) v, u} n K.Carrier,
      gradedUnadjustedOperator.{u, v} T h (inclusion.{u, max (u + 1) v} T n x) =
        inclusion.{u, max (u + 1) v} T n (localFieldMatrixAlternatingOperator.{u, v} T n (h n) x) := by
  let := T.topology
  intro x
  simp only [gradedUnadjustedOperator, inclusion, DirectSum.toModule_lof, LinearMap.comp_apply]

private theorem gradedUnadjusted_unit :
    gradedUnadjustedOperator.{u, v} T h (unit.{u, max (u + 1) v} T) = unit.{u, max (u + 1) v} T := by
  let := T.topology
  unfold unit
  rw [gradedUnadjusted_inclusion.{u, v}, localFieldMatrixAlternatingOperator_rankZero.{u, v},
    LinearMap.id_apply]

set_option maxHeartbeats 2400000 in
private theorem gradedUnadjusted_multiplication_inclusion
    (hx : LocalFieldBinaryProductExactLengthStatement.{u, max (u + 1) v}) (a b : ℕ) :
    letI := T.topology
    ∀ (x : GeneralLinear.FiniteLengthGrothendieckGroup.{max (u + 1) v, u} a K.Carrier)
      (y : GeneralLinear.FiniteLengthGrothendieckGroup.{max (u + 1) v, u} b K.Carrier),
      let U := gradedUnadjustedOperator.{u, v} T h
      let m := multiplication T hx
      U (m (inclusion.{u, max (u + 1) v} T a x) (inclusion.{u, max (u + 1) v} T b y)) =
        m (U (inclusion.{u, max (u + 1) v} T a x)) (U (inclusion.{u, max (u + 1) v} T b y)) := by
  let := T.topology
  intro x y U m
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain ⟨k, hk⟩ := inclusion_zero_eq_smul.{u, max (u + 1) v} T x
    rw [← hk]
    simp only [m, U, map_smul, LinearMap.smul_apply, gradedUnadjusted_unit.{u, v},
      multiplication_unit_left]
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · obtain ⟨k, hk⟩ := inclusion_zero_eq_smul.{u, max (u + 1) v} T y
    rw [← hk]
    simp only [m, U, map_smul, gradedUnadjusted_unit.{u, v}, multiplication_unit_right]
  have hPos := localFieldMatrixAlternating_binaryProduct_positive.{u, v} T ha hb h hx x y
  simp only [m, U, multiplication_homogeneous, gradedUnadjusted_inclusion.{u, v}]
  exact congrArg (inclusion.{u, max (u + 1) v} T (a + b)) hPos

private theorem gradedUnadjusted_multiplication
    (hx : LocalFieldBinaryProductExactLengthStatement.{u, max (u + 1) v})
    (x y : GradedGrothendieckGroup.{u, max (u + 1) v} T) :
    let m := multiplication T hx
    let U := gradedUnadjustedOperator.{u, v} T h
    U (m x y) = m (U x) (U y) := by
  let := T.topology
  intro m U
  have he : U.comp (m.flip y) = (m.flip (U y)).comp U := by
    apply DirectSum.linearMap_ext
    intro a
    apply LinearMap.ext
    intro xa
    let z := inclusion.{u, max (u + 1) v} T a xa
    change U (m z y) = m (U z) (U y)
    have hy : U.comp (m z) = (m (U z)).comp U := by
      apply DirectSum.linearMap_ext
      intro b
      apply LinearMap.ext
      intro yb
      exact gradedUnadjusted_multiplication_inclusion.{u, v} T h hx a b xa yb
    exact LinearMap.congr_fun hy y
  exact LinearMap.congr_fun he x

end Unadjusted

/-- The support-adjusted matrix operator is unital and multiplicative on
the full graded exact Grothendieck group. -/
theorem localFieldGradedAdjustedMultiplicativity :
    LocalFieldGradedAdjustedMultiplicativityStatement.{u, v} := by
  intro F _ T
  let := T.topology
  let K := LocalFieldPackage.ofField F
  let TK : K.TopologicalData := T
  let : TopologicalSpace K.Carrier := TK.topology
  let hx := localFieldBinaryProductExactLength.{u, max (u + 1) v}
  let h := localFieldMatrixParabolicPreservation.{u, v} F T
  let U := gradedUnadjustedOperator.{u, v} TK h
  let d := gradedAdjustedOperator.{u, v} T h
  let m := multiplication.{u, max (u + 1) v} (K := K) T hx
  let j := inclusion.{u, max (u + 1) v} (K := K) T
  let one := unit.{u, max (u + 1) v} (K := K) T
  let s n := adjustOperator.{u, max (u + 1) v} (K := K) T n LinearMap.id
  let S := DirectSum.toModule ℤ ℕ (GradedGrothendieckGroup.{u, max (u + 1) v} (K := K) T)
    (fun n => (j n).comp (s n))
  have hSign := localFieldSupportSignLaws.{u, max (u + 1) v} K T hx
  have he : d = U.comp S := by
    apply DirectSum.linearMap_ext
    intro n
    apply LinearMap.ext
    intro x
    change d (j n x) = U (S (j n x))
    have hInc : S (j n x) = j n (s n x) := by
      simp only [S, j, inclusion, DirectSum.toModule_lof, LinearMap.comp_apply]
    calc
      d (j n x) = j n (adjustOperator TK n (localFieldMatrixAlternatingOperator.{u, v} T n (h n)) x) :=
        gradedAdjustedOperator_homogeneous.{u, v} T h n x
      _ = j n (localFieldMatrixAlternatingOperator.{u, v} T n (h n) (s n x)) :=
        congrArg (j n) (LinearMap.congr_fun (hSign.1 n (localFieldMatrixAlternatingOperator.{u, v} T n (h n))) x)
      _ = U (j n (s n x)) := (gradedUnadjusted_inclusion.{u, v} TK h n (s n x)).symm
      _ = U (S (j n x)) := congrArg U hInc.symm
  have hOne : S one = one := hSign.2.2.2
  have hMul (x y) : S (m x y) = m (S x) (S y) := hSign.2.2.1 x y
  refine ⟨hx, h, ?_, ?_⟩
  · change d one = one
    rw [he, LinearMap.comp_apply, hOne]
    exact gradedUnadjusted_unit.{u, v} TK h
  · intro x y
    change d (m x y) = m (d x) (d y)
    simp only [he, LinearMap.comp_apply, hMul]
    exact gradedUnadjusted_multiplication.{u, v} TK h hx (S x) (S y)

end Langlands.Aubert.LocalFieldGraded
