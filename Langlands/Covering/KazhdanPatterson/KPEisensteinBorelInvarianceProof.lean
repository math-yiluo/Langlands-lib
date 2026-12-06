import Langlands.Covering.KazhdanPatterson.KPEisensteinConvergenceStatement
import Langlands.Covering.GenuineBorelConstantTerm
import Langlands.Global.AdelicGLSiegelShape
import Langlands.Group.GL.BlockUnipotentPattern

/-! # Rational Borel invariance of the Kazhdan–Patterson inducing sections -/

noncomputable section

set_option autoImplicit false

universe u w

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global NumberField
open Langlands.Global.PrimitiveAdelicHeight (diagonalUnit isUnitriangular_mul_diagonal)

attribute [local instance] trivialCoefficientAction

/-- The nonidentity entries of the column block occur in column `j`, above the diagonal. -/
theorem blockUnipotent_borelColumnBlock_val {R : Type*} [CommRing R] {r : ℕ}
    (X : Matrix (Fin r) (Fin r) R) (j : Fin r) :
    (blockUnipotent (Nat.add_sub_of_le j.isLt.le) (borelColumnBlock X j)).val =
      1 + Matrix.of (fun i k => if i < j ∧ k = j then X i j else 0) := by
  let h : j.val + (r - j.val) = r := Nat.add_sub_of_le j.isLt.le
  ext i k
  obtain ⟨i, rfl⟩ := (blockCut h).surjective i
  obtain ⟨k, rfl⟩ := (blockCut h).surjective k
  rw [blockUnipotent_apply_blockCut]
  rcases i with i | i <;> rcases k with k | k
  · have hkj : blockCut h (Sum.inl k) ≠ j := by
      intro he
      have heq := congrArg Fin.val he
      rw [blockCut_inl_val] at heq
      exact k.isLt.ne heq
    simp only [Matrix.fromBlocks_apply₁₁, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
      (blockCut h).injective.eq_iff, Sum.inl.injEq, hkj, and_false, ite_false, add_zero]
  · have hij : blockCut h (Sum.inl i) < j := i.isLt
    have hkj : blockCut h (Sum.inr k) = j ↔ k.val = 0 := by
      rw [Fin.ext_iff, blockCut_inr_val, Nat.add_eq_left]
    have hik : blockCut h (Sum.inl i) ≠ blockCut h (Sum.inr k) := by
      intro he
      cases (blockCut h).injective he
    have hi : Fin.castLE j.isLt.le i = blockCut h (Sum.inl i) := by
      apply Fin.ext
      rw [blockCut_inl_val]
      rfl
    simp only [Matrix.fromBlocks_apply₁₂, borelColumnBlock, Matrix.add_apply, Matrix.one_apply,
      Matrix.of_apply, hi, hij, hkj, hik, true_and, ite_false, zero_add]
  · have hij : ¬ blockCut h (Sum.inr i) < j := by
      change ¬ (blockCut h (Sum.inr i)).val < j.val
      rw [blockCut_inr_val]
      omega
    have hik : blockCut h (Sum.inr i) ≠ blockCut h (Sum.inl k) := by
      intro he
      cases (blockCut h).injective he
    simp only [Matrix.fromBlocks_apply₂₁, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.zero_apply, hij, hik, false_and, ite_false, zero_add]
  · have hij : ¬ blockCut h (Sum.inr i) < j := by
      change ¬ (blockCut h (Sum.inr i)).val < j.val
      rw [blockCut_inr_val]
      omega
    simp only [Matrix.fromBlocks_apply₂₂, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
      (blockCut h).injective.eq_iff, Sum.inr.injEq, hij, false_and, ite_false, add_zero]

/-- Block unipotents generate all upper unitriangular matrices, by taking columns in decreasing
order. The proof maintains the product formed by the columns below the current cutoff. -/
theorem upperUnipotent_mem_of_blockUnipotent {R : Type*} [CommRing R] {r : ℕ}
    (H : Subgroup (Langlands.GeneralLinear r R))
    (hH : ∀ {a b : ℕ} (h : a + b = r) (X : Matrix (Fin a) (Fin b) R),
      blockUnipotent h X ∈ H) (v : upperUnipotent r R) : v.val ∈ H := by
  let X := v.val.val
  let P (m : ℕ) : Matrix (Fin r) (Fin r) R :=
    Matrix.of fun i j => if i < j ∧ j.val < m then X i j else 0
  have aux (m : ℕ) (hm : m ≤ r) : ∃ g ∈ H, g.val = 1 + P m := by
    induction m with
    | zero =>
      refine ⟨1, H.one_mem, ?_⟩
      ext i j
      simp [P]
    | succ m ih =>
      let j : Fin r := ⟨m, hm⟩
      let h : m + (r - m) = r := Nat.add_sub_of_le (Nat.le_of_lt hm)
      obtain ⟨g, hg, hval⟩ := ih (Nat.le_of_lt hm)
      refine ⟨blockUnipotent h (borelColumnBlock X j) * g, H.mul_mem (hH h _) hg, ?_⟩
      let Z : Matrix (Fin r) (Fin r) R :=
        Matrix.of fun i k => if i < j ∧ k = j then X i j else 0
      have hzero : Z * P m = 0 := by
        ext i k
        rw [Matrix.mul_apply, Matrix.zero_apply]
        apply Finset.sum_eq_zero
        intro l _
        by_cases hl : l = j
        · subst l
          have hk : ¬ (j < k ∧ k.val < m) := by
            change ¬ (m < k.val ∧ k.val < m)
            omega
          simp [P, hk]
        · simp [Z, hl]
      have hadd : Z + P m = P (m + 1) := by
        ext i k
        by_cases hk : k = j
        · subst k
          simp [P, Z, j]
        · have hkval : k.val ≠ m := fun e => hk (Fin.ext e)
          have hlt : k.val < m + 1 ↔ k.val < m := by omega
          simp [P, Z, hk, hlt]
      rw [Units.val_mul, hval, blockUnipotent_borelColumnBlock_val]
      change (1 + Z) * (1 + P m) = 1 + P (m + 1)
      rw [add_mul, one_mul, mul_add, mul_one, hzero, add_zero, add_assoc, add_comm (P m) Z, hadd]
  obtain ⟨g, hg, hval⟩ := aux r le_rfl
  have heq : g = v.val := by
    apply Units.ext
    rw [hval]
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [P, hij, hij.ne, X]
    · simp [P, X]
    · simp [P, hji.not_gt, hji.ne', v.property.1 hji, X]
  exact heq ▸ hg

/-- The left laws of a Kazhdan–Patterson inducing section imply invariance under the lifted
rational Borel used to index the Eisenstein sum. -/
theorem kpEisensteinSectionsBorelInvariance : KPEisensteinSectionsBorelInvariance.{u, w} := by
  intro K _ _ n _ r A _ D c _ _ hOpen hπ hA σ hσ ω f hf γ hγ g
  let := D.adelicTopology
  let p := kpNumberFieldAdelicProjection D
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  obtain ⟨hind, htor⟩ := Submodule.mem_inf.mp hf
  have hu : ∀ {a b : ℕ} (h : a + b = r) (x : AdelicBlockUnipotent K a b)
      (e : D.cocycle.Extension), f (U.lift h x * e) = f e :=
    ((mem_borelInducedFunctions p U _ _ ω f).mp hind).2.2.2.2
  have ht := (mem_rationalTorusInvariantFunctions σ f).mp htor
  let H : Subgroup (RationalGL K r) :=
    { carrier := {δ | ∀ e, f (σ δ * e) = f e}
      one_mem' := fun e => by simp
      mul_mem' := fun {x y} hx hy e => by rw [map_mul, mul_assoc, hx, hy]
      inv_mem' := fun {x} hx e => by simpa [mul_assoc] using (hx (σ x⁻¹ * e)).symm }
  have hblock {a b : ℕ} (h : a + b = r) (X : Matrix (Fin a) (Fin b) K) :
      blockUnipotent h X ∈ H := fun e => by
    rw [← U.lift_rational h X]
    exact hu h (Multiplicative.ofAdd (X.map (diagonal K))) e
  have hupper := (BlockShape.singletons_mem_parabolic_iff K γ).mp hγ
  let t : Fin r → Kˣ := diagonalUnit γ hupper
  let d := GroupScheme.GeneralLinear.diagonalMatrixUnits K t
  have hunitri : γ * d⁻¹ ∈ upperUnipotent r K := by
    change (γ * d⁻¹).val.IsUpperTriangular ∧ ∀ i, (γ * d⁻¹).val i i = 1
    have hd : d⁻¹ = GroupScheme.GeneralLinear.diagonalMatrixUnits K (t⁻¹) :=
      (map_inv _ t).symm
    rw [hd, Units.val_mul, GroupScheme.GeneralLinear.diagonalMatrixUnits_val]
    exact isUnitriangular_mul_diagonal hupper t (fun _ => rfl)
  have hv := upperUnipotent_mem_of_blockUnipotent H hblock ⟨γ * d⁻¹, hunitri⟩
  have hd : d ∈ H := ht t
  exact (show γ ∈ H from by simpa only [inv_mul_cancel_right] using H.mul_mem hv hd) g

end Langlands.KazhdanPatterson
