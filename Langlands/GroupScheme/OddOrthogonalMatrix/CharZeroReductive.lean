import Langlands.GroupScheme.OddOrthogonalMatrix.Reductive
import Langlands.GroupScheme.OddOrthogonalMatrix.Roots
import Langlands.GroupScheme.Quaternionic.ScalarNormOneReindex
import Langlands.GroupScheme.CliffordSpin.ScalarNormOneConnectedness
import Langlands.GroupScheme.Dynamic.UnipotentConnected

/-! # The split odd special orthogonal group in every rank in characteristic zero -/

noncomputable section

universe u
set_option maxHeartbeats 1000000
open CategoryTheory AlgebraicGeometry
open scoped Matrix CategoryTheory.MonObj

namespace Langlands.GroupScheme.OddOrthogonalMatrix

open Quaternionic.FirstKindInvolution Quaternionic.ScalarNormOnePoints

variable {l : Type} [Fintype l] [DecidableEq l] {K : Type u} [Field K]

private theorem short_diff (a : l ⊕ l) (v : Index l → K) :
    shortMatrix a 1 *ᵥ v - v =
      Pi.single (Sum.inl ()) (-2 * v (Sum.inr a)) +
      Pi.single (Sum.inr a.swap) (v (Sum.inl ()) - v (Sum.inr a)) := by
  funext i
  simp [shortMatrix, Matrix.add_mulVec, Matrix.single_mulVec, Pi.single_apply,
    Function.update_apply]
  split_ifs <;> ring

variable [CharZero K]

/-- First and second differences of the parameter-one short root matrices
extract the hyperbolic basis vectors from any nonzero stable subspace. -/
theorem single_mem_of_short_stable (W : Submodule K (Index l → K))
    (hW : W ≠ ⊥) (hs : ∀ a : l ⊕ l, ∀ v ∈ W, shortMatrix a (1 : K) *ᵥ v ∈ W)
    (b : l ⊕ l) : Pi.single (Sum.inr b) (1 : K) ∈ W := by
  have hd (a : l ⊕ l) (v : Index l → K) (hv : v ∈ W) :
      Pi.single (Sum.inl ()) (-2 * v (Sum.inr a)) +
        Pi.single (Sum.inr a.swap) (v (Sum.inl ()) - v (Sum.inr a)) ∈ W := by
    rw [← short_diff]
    exact W.sub_mem (hs a v hv) hv
  obtain ⟨v, hv, hz⟩ := (Submodule.ne_bot_iff W).mp hW
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ W, w (Sum.inl ()) ≠ 0 := by
    by_cases h : v (Sum.inl ()) = 0
    · obtain ⟨a, ha⟩ : ∃ a : l ⊕ l, v (Sum.inr a) ≠ 0 := by
        by_contra! hn
        apply hz
        funext i
        rcases i with ⟨⟩ | i
        · exact h
        · exact hn i
      exact ⟨_, hd a v hv, by simp [ha]⟩
    · exact ⟨v, hv, h⟩
  have hscale (x : K) (hx : x ≠ 0) (hm : Pi.single (Sum.inr b) x ∈ W) :
      Pi.single (Sum.inr b) (1 : K) ∈ W := by
    have ht := W.smul_mem x⁻¹ hm
    rwa [← Pi.single_smul, smul_eq_mul, inv_mul_cancel₀ hx] at ht
  have hswap : b.swap ≠ b := by cases b <;> simp
  by_cases h : w (Sum.inr b.swap) = 0
  · apply hscale _ hw0
    simpa [h] using hd b.swap w hw
  · apply hscale (-2 * w (Sum.inr b.swap)) (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) h)
    simpa [Pi.single_apply, hswap, Ne.symm hswap] using hd b.swap _ (hd b.swap w hw)

variable (l K)

/-- The full split odd norm-one group has trivial unipotent radical,
including when the hyperbolic index is empty or a singleton. -/
theorem hasTrivialUnipotentRadical_charZero :
    HasTrivialUnipotentRadical (groupScheme l K) := by
  intro H i _ _ _ hU hN
  let W := MatrixRepresentation.fixedSubmodule (i ≫ inclusion K)
  obtain ⟨v, hv0, hv⟩ := hU (Index l) (i ≫ inclusion K)
  have hW : W ≠ ⊥ := (Submodule.ne_bot_iff W).mpr ⟨v, hv, hv0⟩
  have hshort (a : l ⊕ l) (w : Index l → K) (hw : w ∈ W) : shortMatrix a 1 *ᵥ w ∈ W := by
    apply mulVec_mem_fixedSubmodule K i (shortUnits a (Multiplicative.ofAdd (1 : K)))
      (fun T => shortOnePoint K a T) (fun T => ?_) (fun T h => ?_) hw
    · rw [pointMatrix_shortOnePoint]
      change shortMatrix a (1 : Γ(T.left, ⊤)) = (shortMatrix a (1 : K)).map (scalarMap T)
      rw [shortMatrix_map, _root_.map_one]
    · have hc := hN T (shortOnePoint K a T)⁻¹ (h ≫ i.hom.hom) trivial
        (SubgroupFunctor.mem_range.mpr ⟨h, rfl⟩)
      rw [inv_inv] at hc
      exact SubgroupFunctor.mem_range.mp hc
  have hi := hom_eq_one_of_even_fixed K i (single_mem_of_short_stable W hW hshort)
  apply SubgroupFunctor.ext
  intro T
  ext x
  rw [SubgroupFunctor.bot_carrier, Subgroup.mem_bot]
  constructor
  · rintro hx
    obtain ⟨h, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [hi, MonObj.comp_one]
  · rintro rfl
    exact Subgroup.one_mem _

/-- Connectedness in characteristic zero follows from the connected families
of products of pairs of reflections for the scalar quadratic form. -/
theorem connectedSpace_charZero : ConnectedSpace (groupScheme l K).X.left := by
  let : Invertible (2 : K) := invertibleOfNonzero two_ne_zero
  let e := Fintype.equivFin (Index l)
  let Q := formMatrix l K
  have hp : (scalar K).IsNondegenerateQuadratic (form l K) := by
    apply Matrix.vecMul_injective_iff_isUnit.mp
    change Function.Injective ((scalar K).polar (form l K)).vecMulLinear
    exact LinearMap.ker_eq_bot.mp (polarKernel_eq_bot (l := l) (K := K) two_ne_zero)
  have hq : (scalar K).IsNondegenerateQuadratic (reindexForm e Q) := by
    change IsUnit ((Matrix.reindexRingEquiv K e) ((scalar K).polar (form l K)))
    exact IsUnit.map (Matrix.reindexRingEquiv K e) hp
  let := CliffordSpin.connectedSpace_scalarNormOne _ hq
  exact DynamicConnected.connectedSpace_of_iso (reindexGroupIso e Q)

/-- Connected reductivity of the split odd special orthogonal group in
characteristic zero, without a lower bound on the rank. -/
theorem isConnectedReductive_charZero : IsConnectedReductive (groupScheme l K) where
  smooth := inferInstance
  isAffineHom := inferInstance
  connectedSpace := connectedSpace_charZero l K
  hasTrivialGeometricUnipotentRadical := HasTrivialUnipotentRadical.of_iso
    (baseChangeModelIso (l := l) (toAlgebraicClosure K))
    (hasTrivialUnipotentRadical_charZero l (AlgebraicClosure K))

/-- Maximality of the diagonal torus in the full split odd group. -/
theorem isMaximalTorus_diagonalTorus_charZero : IsMaximalTorus (diagonalTorus l K) := by
  let := connectedSpace_charZero l K
  have : IsAffineHom (splitTorus.commGroupScheme (Spec (CommRingCat.of K))
      (ULift.{u} l)).toGrp.X.hom := isAffineHom_splitTorus _ _
  refine isMaximalTorus_of_finrank_zeroWeight _ (isSplitSubtorus_diagonalTorus l K).1
    (isSplitSubtorus_diagonalTorus l K).2 ?_
  rw [finrank_weightSpace_zero]
  have h := splitTorus.finrank_lieKernel (ULift.{u} l) K
  rw [Nat.card_ulift, Nat.card_eq_fintype_card] at h
  exact h.symm

end Langlands.GroupScheme.OddOrthogonalMatrix
