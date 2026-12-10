import Langlands.Representation.RealReductive.UnitaryLieConeTraceBoost
import Langlands.Representation.RealReductive.UnitaryProductFactors
import Langlands.Shimura.Unitary.SignatureBoostStandard

/-!
# The cone trace in product boost coordinates

The compact factors preserve the cone trace. In boost coordinates, the
remaining dependence on the group variables is a weighted sum of squared
radii of the rectangular entries.
-/

open Langlands.Shimura Matrix
open scoped BigOperators

namespace Langlands.RealReductive

noncomputable section

variable {ι : Type*} [Fintype ι] {n : ℕ} (p : ι → ℕ)

local notation "Angles" => TorusAngles ι n
local notation "G" => productUnitaryGroup ι n p
local notation "Pos" i:max => Fin (min n (p i))
local notation "Neg" i:max => Fin (n - min n (p i))
local notation "Cross" i:max => Matrix (Pos i) (Neg i) ℂ
local notation "Compact" i:max => unitaryGroup (Pos i) ℂ × unitaryGroup (Neg i) ℂ
local notation "Split" i:max => signatureSplitFinEquiv n (p i)
local notation "Reindex" i:max => Matrix.reindexAlgEquiv ℂ ℂ (Split i)

/-- Take the boost and compact factors in each signature component. -/
def unitaryLieBoostProduct : (∀ i, Cross i × Compact i) ≃ₜ G :=
  (Homeomorph.piCongrRight fun i =>
    signatureBoostStandardTrivialization (n := n) (r := p i)).trans
      (unitaryProductFactorEquiv p).symm.toHomeomorph

omit [Fintype ι] in
private theorem unitaryLieBoostProduct_matrix (x : ∀ i, Cross i × Compact i) (i : ι) :
    unitaryMatrices ι n p (unitaryLieBoostProduct p x) i =
      (Reindex i) (signatureBoostMatrix (x i).1 *
        fromBlocks ((x i).2.1 : Matrix (Pos i) (Pos i) ℂ) 0 0
          ((x i).2.2 : Matrix (Neg i) (Neg i) ℂ)) := by
  have h := unitaryProductFactorEquiv_matrix p (unitaryLieBoostProduct p x) i
  rw [← h]
  change (((unitaryProductFactorEquiv p)
    ((unitaryProductFactorEquiv p).symm
      (fun j => signatureBoostStandardTrivialization (n := n) (r := p j) (x j))) i).val :
        Matrix (Fin n) (Fin n) ℂ) = _
  rw [ContinuousMulEquiv.apply_symm_apply, signatureBoostStandardTrivialization_matrix]

omit [Fintype ι] in
private theorem unitaryLieBoostProduct_one_matrix (B : ∀ i, Cross i) (i : ι) :
    unitaryMatrices ι n p (unitaryLieBoostProduct p (fun j => (B j, 1))) i =
      (Reindex i) (signatureBoostMatrix (B i)) := by
  rw [unitaryLieBoostProduct_matrix]
  change (Reindex i) (signatureBoostMatrix (B i) * fromBlocks 1 0 0 1) = _
  rw [fromBlocks_one, mul_one]

private theorem unitaryLieConeTrace_conj_boostProduct_eq_one
    (x : ∀ i, Cross i × Compact i) (X : ProductMatrices ι n) :
    unitaryLieConeTrace p (unitaryLieMatrixConjugation (unitaryLieBoostProduct p x) X) =
      unitaryLieConeTrace p
        (unitaryLieMatrixConjugation (unitaryLieBoostProduct p (fun i => ((x i).1, 1))) X) := by
  simp only [unitaryLieConeTrace_apply, unitaryLieHermitianCoordinate_conj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [unitaryLieBoostProduct_matrix, unitaryLieBoostProduct_one_matrix, map_mul]
  let k := (x i).2
  let D := fromBlocks (k.1 : Matrix (Pos i) (Pos i) ℂ) 0 0
    (k.2 : Matrix (Neg i) (Neg i) ℂ)
  let U := (Reindex i) (signatureBoostMatrix (x i).1)
  let H := unitaryLieHermitianCoordinate p X i
  change (trace ((U * (Reindex i) D)ᴴ * H * (U * (Reindex i) D))).re =
    (trace (Uᴴ * H * U)).re
  have hk : D * Dᴴ = 1 := by
    have hpos : (k.1 : Matrix (Pos i) (Pos i) ℂ) * (k.1 : Matrix (Pos i) (Pos i) ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self k.1
    have hneg : (k.2 : Matrix (Neg i) (Neg i) ℂ) * (k.2 : Matrix (Neg i) (Neg i) ℂ)ᴴ = 1 :=
      Unitary.coe_mul_star_self k.2
    dsimp only [D]
    rw [fromBlocks_conjTranspose, fromBlocks_multiply]
    simp [hpos, hneg, fromBlocks_one]
  have hD : (Reindex i) D * ((Reindex i) D)ᴴ = 1 := by
    rw [show ((Reindex i) D)ᴴ = (Reindex i) Dᴴ from rfl, ← map_mul, hk, map_one]
  congr 1
  calc
    _ = trace (((Reindex i) D)ᴴ * (Uᴴ * H * U) * (Reindex i) D) := by
      rw [conjTranspose_mul]
      congr 1
      noncomm_ring
    _ = trace (Uᴴ * H * U) := by
      rw [trace_mul_comm, ← Matrix.mul_assoc, hD, Matrix.one_mul]

/-- Twice the angle gap from a positive index to a negative index. -/
def unitaryLieBoostWeights (θ : Angles) (i : ι) (j : Pos i × Neg i) : ℝ :=
  2 * (θ (i, (Split i) (Sum.inl j.1)) - θ (i, (Split i) (Sum.inr j.2)))

omit [Fintype ι] in
theorem unitaryLieBoostWeights_pos {θ : Angles} (hθ : θ ∈ unitaryLiePositiveAngles p)
    (i : ι) (j : Pos i × Neg i) : 0 < unitaryLieBoostWeights p θ i j := by
  have hp := hθ (i, (Split i) (Sum.inl j.1))
  have hn := hθ (i, (Split i) (Sum.inr j.2))
  simp only [signatureSplitFinEquiv_inl_lt, ite_true] at hp
  simp only [not_lt.mpr (signatureSplitFinEquiv_inr_ge j.2), ite_false] at hn
  unfold unitaryLieBoostWeights
  linarith

theorem unitaryLieConeTrace_torusAngleMap (θ : Angles) :
    unitaryLieConeTrace p (torusAngleMap ι n θ) =
      ∑ i, ∑ a : Fin n, if a.val < p i then θ (i, a) else -θ (i, a) := by
  simp only [unitaryLieConeTrace_apply, unitaryLieHermitianCoordinate_torusAngleMap,
    Matrix.trace_diagonal, Complex.re_sum, Complex.ofReal_re]

/-- The cone trace of the conjugate is the diagonal value plus the sum of
the weighted squared radii of the rectangular entries. -/
theorem unitaryLieConeTrace_conj_boostProduct (x : ∀ i, Cross i × Compact i) (θ : Angles) :
    unitaryLieConeTrace p
        (unitaryLieMatrixConjugation (unitaryLieBoostProduct p x) (torusAngleMap ι n θ)) =
      unitaryLieConeTrace p (torusAngleMap ι n θ) +
        ∑ i, ∑ j : Pos i × Neg i,
          unitaryLieBoostWeights p θ i j * ‖(x i).1 j.1 j.2‖ ^ 2 := by
  rw [unitaryLieConeTrace_conj_boostProduct_eq_one,
    unitaryLieConeTrace_conj_torusAngleMap_of_isHermitian]
  · rw [unitaryLieConeTrace_torusAngleMap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => congrArg (fun r : ℝ => _ + r) ?_
    rw [unitaryLieBoostProduct_one_matrix]
    let M := (Reindex i) (signatureBoostMatrix (x i).1)
    let gap (a b : Fin n) : ℝ :=
      if a.val < p i ∧ p i ≤ b.val then (θ (i, a) - θ (i, b)) * ‖M a b‖ ^ 2 else 0
    change 2 * (∑ a, ∑ b, gap a b) = _
    rw [← (Split i).sum_comp (fun a => ∑ b, gap a b)]
    simp_rw [← (Split i).sum_comp (gap _)]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_sum_type, gap, signatureSplitFinEquiv_inl_lt,
      not_le.mpr (signatureSplitFinEquiv_inl_lt (n := n) (r := p i) _),
      signatureSplitFinEquiv_inr_ge,
      not_lt.mpr (signatureSplitFinEquiv_inr_ge (n := n) (r := p i) _),
      true_and, false_and, ite_true, ite_false, Finset.sum_const_zero, zero_add, add_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hM : M ((Split i) (Sum.inl a)) ((Split i) (Sum.inr b)) = (x i).1 a b := by
      change signatureBoostMatrix (x i).1
        ((Split i).symm ((Split i) (Sum.inl a))) ((Split i).symm ((Split i) (Sum.inr b))) = _
      simp [signatureBoostMatrix]
    rw [hM, unitaryLieBoostWeights, mul_assoc]
  · intro i
    rw [unitaryLieBoostProduct_one_matrix]
    change ((Reindex i) (signatureBoostMatrix (x i).1))ᴴ = _
    rw [show ((Reindex i) (signatureBoostMatrix (x i).1))ᴴ =
      (Reindex i) (signatureBoostMatrix (x i).1)ᴴ from rfl,
      (signatureBoostMatrix_isHermitian (x i).1).eq]

end

end Langlands.RealReductive
