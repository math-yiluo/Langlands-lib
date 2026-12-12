import Langlands.GroupScheme.Examples.FiniteHermitianBasisCount
import Langlands.GroupScheme.Examples.HermitianMatrixDeterminant

/-! # The finite special unitary order -/

noncomputable section

open Matrix Module
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.GroupScheme.FiniteHermitian

open SU3Root HermitianMatrix

universe u

variable {K L : Type u} [Field K] [Field L] [Algebra K L]
  [Algebra.IsQuadraticExtension K L] [Algebra.IsSeparable K L]

private def matrixLinearEquiv (n : ℕ) :
    GL (Fin n) L ≃ ((Fin n → L) ≃ₗ[L] (Fin n → L)) :=
  GeneralLinearGroup.toLin.toEquiv.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv L (Fin n → L)).toEquiv

private theorem preserves_iff_linearFirst {n : ℕ} (H : Form (fieldInvolution K L) (Fin n))
    (g : GL (Fin n) L) :
    Preserves H (g : Matrix (Fin n) (Fin n) L) ↔
      ∀ x y, H.linearFirst (matrixLinearEquiv n g x) (matrixLinearEquiv n g y) = H.linearFirst x y := by
  let c := fieldInvolution K L
  let M : Matrix (Fin n) (Fin n) L := g
  let G : Matrix (Fin n) (Fin n) L := H.gram
  have hbar (y : Fin n → L) : (fun i => c.bar ((M *ᵥ y) i)) =
      M.map c.bar *ᵥ (fun i => c.bar (y i)) :=
    funext fun i => RingHom.map_mulVec c.bar.toRingHom M y i
  have hp (x y : Fin n → L) :
      H.linearFirst (matrixLinearEquiv n g x) (matrixLinearEquiv n g y) =
        (fun i => c.bar (y i)) ⬝ᵥ ((HermitianMatrix.adjoint c M * G * M) *ᵥ x) := by
    rw [H.linearFirst_eq_dotProduct]
    change (fun i => c.bar ((M *ᵥ y) i)) ⬝ᵥ (G *ᵥ (M *ᵥ x)) = _
    rw [hbar, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec]
    rfl
  change HermitianMatrix.adjoint c M * G * M = G ↔ _
  constructor
  · intro hg x y
    rw [hp, hg]
    exact (H.linearFirst_eq_dotProduct x y).symm
  · intro hg
    ext i j
    specialize hg (Pi.single j 1) (Pi.single i 1)
    rw [hp, H.linearFirst_eq_dotProduct] at hg
    simpa [dotProduct, Pi.single_apply, Matrix.mulVec_single_one] using hg

/-- Evaluating a unitary matrix on an orthonormal basis identifies the unitary
group with the full ordered orthonormal families. -/
def unitaryEquivOrthonormalFamilies {n : ℕ} (H : Form (fieldInvolution K L) (Fin n))
    (b : Basis (Fin n) L (Fin n → L)) (hb : IsOrthonormal H.linearFirst b) :
    unitarySubgroup H ≃ OrthonormalFamilies H.linearFirst n := by
  let basis (x : OrthonormalFamilies H.linearFirst n) : Basis (Fin n) L (Fin n → L) :=
    basisOfLinearIndependentOfCardEqFinrank' x.val
      (LinearMap.linearIndependent_of_isOrthoᵢ x.property.1 (fun i => (x.property.2 i).trans_ne one_ne_zero))
      (by simp)
  have hbasis (x : OrthonormalFamilies H.linearFirst n) : ⇑(basis x) = x.val := by simp [basis]
  let e (x : OrthonormalFamilies H.linearFirst n) := b.equivFun.trans (basis x).equivFun.symm
  have he (x : OrthonormalFamilies H.linearFirst n) (i : Fin n) : e x (b i) = x.val i := by
    change (basis x).equivFun.symm (b.equivFun (b i)) = x.val i
    have hbi : b.equivFun (b i) = Pi.single i 1 := by
      apply b.equivFun.symm.injective
      rw [LinearEquiv.symm_apply_apply, Basis.equivFun_symm_single]
    rw [hbi, Basis.equivFun_symm_single, hbasis]
  let g (x : OrthonormalFamilies H.linearFirst n) := (matrixLinearEquiv n).symm (e x)
  have hg (x : OrthonormalFamilies H.linearFirst n) : matrixLinearEquiv n (g x) = e x :=
    (matrixLinearEquiv n).apply_symm_apply _
  let forward (a : unitarySubgroup H) : OrthonormalFamilies H.linearFirst n := by
    have ha := (preserves_iff_linearFirst H a.val).mp a.property
    refine ⟨fun i => matrixLinearEquiv n a.val (b i), ?_, fun i => (ha _ _).trans (hb.2 i)⟩
    intro i j hij
    exact (ha _ _).trans (hb.1 hij)
  refine ⟨forward, ?_, ?_, ?_⟩
  · intro x
    refine ⟨g x, (preserves_iff_linearFirst H (g x)).mpr ?_⟩
    intro y z
    rw [hg]
    have hbx : IsOrthonormal H.linearFirst (basis x) := by rw [hbasis]; exact x.property
    rw [pairing_eq_sum_of_orthonormal _ _ hbx (e x y) (e x z),
      pairing_eq_sum_of_orthonormal _ b hb y z]
    have hcoord (v : Fin n → L) : (basis x).equivFun (e x v) = b.equivFun v :=
      (basis x).equivFun.apply_symm_apply _
    rw [hcoord y, hcoord z]
  · intro a
    apply Subtype.ext
    apply (matrixLinearEquiv n).injective
    change matrixLinearEquiv n (g (forward a)) = matrixLinearEquiv n a.val
    rw [hg]
    exact b.ext' (he (forward a))
  · intro x
    apply Subtype.ext
    funext i
    change matrixLinearEquiv n (g x) (b i) = x.val i
    rw [hg, he]

set_option maxHeartbeats 600000 in
/-- The unitary group order is the product of successive norm-one vector counts. -/
theorem card_unitarySubgroup [Finite L] {n : ℕ} (H : Form (fieldInvolution K L) (Fin n)) :
    Nat.card (unitarySubgroup H) = ∏ i : Fin n, Nat.card (NormOneVectors K L (i.val + 1)) := by
  have hd : finrank L (Fin n → L) = n := by simp
  obtain ⟨b, hb⟩ := exists_orthonormalBasis H.linearFirst H.bar_linearFirst H.eq_zero_of_pairing_right
  let b' : Basis (Fin n) L (Fin n → L) := b.reindex (finCongr hd)
  have hb' : IsOrthonormal H.linearFirst b' := by
    refine ⟨?_, ?_⟩
    · intro i j hij
      simp only [Function.onFun, b', Basis.reindex_apply]
      exact hb.1 ((finCongr hd).symm.injective.ne hij)
    · intro i
      simp only [b', Basis.reindex_apply]
      exact hb.2 _
  exact (Nat.card_congr (unitaryEquivOrthonormalFamilies H b' hb')).trans
    (card_orthonormalFamilies H.linearFirst H.bar_linearFirst H.eq_zero_of_pairing_right n hd)

omit [Algebra.IsSeparable K L] in
private theorem card_normKer [Finite K] [Finite L] :
    Nat.card (Units.map (Algebra.norm K (S := L))).ker = Nat.card K + 1 := by
  let e : (Units.map (Algebra.norm K (S := L))).ker ≃ {x : L // Algebra.norm K x = 1} := {
    toFun := fun a => ⟨a.val.val, congrArg Units.val a.property⟩
    invFun := fun x => ⟨Units.mk0 x.val (fun h => by
      have hx := x.property
      rw [h, Algebra.norm_zero] at hx
      exact zero_ne_one hx), Units.ext x.property⟩
    left_inv := fun _ => Subtype.ext (Units.ext rfl)
    right_inv := fun _ => rfl }
  rw [Nat.card_congr e, card_normFiber K L (Algebra.IsQuadraticExtension.finrank_eq_two K L) 1,
    ite_eq_right one_ne_zero]

private theorem card_specialUnitary_mul [Finite K] [Finite L] {n : ℕ}
    (H : Form (fieldInvolution K L) (Fin (n + 1))) :
    Nat.card (specialUnitarySubgroup H) * (Nat.card K + 1) = Nat.card (unitarySubgroup H) := by
  let f : GL (Fin (n + 1)) L →* Lˣ := GeneralLinearGroup.det
  let N := (Units.map (Algebra.norm K (S := L))).ker
  have hrange : (unitarySubgroup H).map f = N := by
    ext a
    constructor
    · rintro ⟨g, hg, rfl⟩
      change Units.map (Algebra.norm K) (f g) = 1
      apply Units.ext
      apply (algebraMap K L).injective
      change algebraMap K L (Algebra.norm K (f g : L)) = algebraMap K L 1
      rw [algebraMap_norm_eq_bar_mul, map_one]
      exact bar_det_mul_det_eq_one H g hg
    · intro ha
      have hnorm : (fieldInvolution K L).bar (a : L) * (a : L) = 1 := by
        rw [← algebraMap_norm_eq_bar_mul, ← map_one (algebraMap K L)]
        exact congrArg (fun u : Kˣ => algebraMap K L (u : K)) ha
      exact exists_unitary_det_eq (Nat.succ_pos n) H a hnorm
  have hk : (f.subgroupMap (unitarySubgroup H)).ker =
      (specialUnitarySubgroup H).subgroupOf (unitarySubgroup H) := by
    rw [Subgroup.ker_subgroupMap]
    change f.ker.subgroupOf (unitarySubgroup H) =
      (unitarySubgroup H ⊓ f.ker).subgroupOf (unitarySubgroup H)
    rw [inf_comm (unitarySubgroup H), Subgroup.inf_subgroupOf_right]
  have h := Subgroup.card_ker_mul_card_of_surjective (f.subgroupMap_surjective (unitarySubgroup H))
  have hle : specialUnitarySubgroup H ≤ unitarySubgroup H := inf_le_left
  rw [hk, hrange, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv,
    card_normKer (K := K) (L := L)] at h
  exact h

/-- In positive dimension the special unitary group order omits the
one-dimensional norm-one vector factor from the unitary group order. -/
theorem card_specialUnitarySubgroup [Finite K] [Finite L] {n : ℕ}
    (H : Form (fieldInvolution K L) (Fin (n + 1))) :
    Nat.card (specialUnitarySubgroup H) = ∏ i : Fin n, Nat.card (NormOneVectors K L (i.val + 2)) := by
  have h₁ : Nat.card (NormOneVectors K L 1) = Nat.card K + 1 := by
    have h : (Nat.card (NormOneVectors K L 1) : ℤ) = ((Nat.card K + 1 : ℕ) : ℤ) := by
      simpa using card_normOneVectors_succ K L (Algebra.IsQuadraticExtension.finrank_eq_two K L) 0
    exact_mod_cast h
  apply Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (Nat.card K))
  rw [card_specialUnitary_mul H, card_unitarySubgroup H, Fin.prod_univ_succ]
  simpa only [Fin.val_zero, zero_add, h₁, Fin.val_succ, Nat.add_assoc] using
    (mul_comm (Nat.card K + 1) (∏ i : Fin n, Nat.card (NormOneVectors K L (i.val + 2))))

end Langlands.GroupScheme.FiniteHermitian
