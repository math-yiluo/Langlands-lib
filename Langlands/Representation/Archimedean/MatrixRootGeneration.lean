import Langlands.Group.GL.OppositeRootNonsolvable
import Langlands.Representation.Archimedean.SpecialLinearHighestWeight
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Elementary generation of matrix groups and trace-zero Lie algebras -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

open LieAlgebra.SpecialLinear (sl single)
open SpecialLinearWeights (Eoff Ed zeroIdx decomp val_Ed zeroIdx_eq lie_Eoff_Eoff)
open Langlands.GeneralLinear
open Langlands.GeneralLinear.OppositeRootNonsolvable (rootDiagonal rootDiagonal_mem rootDiagonal_val)
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over an algebraically closed field, scalar matrices and the elementary root groups
generate the full general linear group. -/
theorem generalLinear_eq_top_of_scalar_transvection {k : Type*} [Field k] [IsAlgClosed k]
    {n : ℕ} (hn : 1 < n) (H : Subgroup (GeneralLinear n k))
    (hscalar : ∀ a : kˣ, scalar a ∈ H)
    (hroot : ∀ (i j : Fin n) (hij : i ≠ j) (c : k), transvectionUnit i j hij c ∈ H) : H = ⊤ := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hdetker : (determinant (n := n) (R := k)).ker ≤ H := by
    rw [← Matrix.SpecialLinearGroup.range_toGL_eq_ker_det]
    rintro g ⟨s, rfl⟩
    apply Matrix.SpecialLinearGroup.diagonal_transvection_induction'
      (fun z => Matrix.SpecialLinearGroup.toGL z ∈ H) s
    · intro i j hij a ha
      have he : Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.diag2n hij a ha) =
          rootDiagonal i j hij a := Units.ext (rootDiagonal_val i j hij a ha).symm
      rw [he]
      exact rootDiagonal_mem H i j hij (hroot i j hij) (hroot j i hij.symm) a
    · intro i j hij a
      have he : Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection hij a) =
          transvectionUnit i j hij a := Units.ext rfl
      rw [he]
      exact hroot i j hij a
    · intro a b ha hb
      rw [map_mul]
      exact H.mul_mem ha hb
  apply eq_top_iff.mpr
  intro g _
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (determinant g : k) (Nat.zero_lt_of_lt hn)
  have ha0 : a ≠ 0 := by
    intro h
    apply (determinant g).ne_zero
    rw [← ha, h, zero_pow (Nat.ne_of_gt (Nat.zero_lt_of_lt hn))]
  let u := Units.mk0 a ha0
  let s : GeneralLinear n k := scalar u
  have hs : determinant s = determinant g := by
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
    exact Units.ext (by change a ^ n = (determinant g : k); exact ha)
  have hrest : s⁻¹ * g ∈ (determinant (n := n) (R := k)).ker := by
    change determinant (s⁻¹ * g) = 1
    rw [map_mul, map_inv, hs, inv_mul_cancel]
  have hmem : s * (s⁻¹ * g) ∈ H := H.mul_mem (hscalar u) (hdetker hrest)
  simpa only [mul_inv_cancel_left] using hmem

/-- The off-diagonal root directions generate the complex trace-zero Lie algebra. -/
theorem sl_lieSubalgebra_eq_top_of_single {n : ℕ}
    (P : LieSubalgebra ℂ (sl (Fin n) ℂ))
    (hs : ∀ (i j : Fin n) (hij : i ≠ j), single i j hij (1 : ℂ) ∈ P) : P = ⊤ := by
  have ho (i j : Fin n) : Eoff i j ∈ P := by
    by_cases h : i = j
    · simpa only [Eoff, dite_eq_left h] using P.zero_mem
    · simpa only [Eoff, dite_eq_right h] using hs i j h
  have hd (i : Fin n) : Ed i ∈ P := by
    by_cases h : i = zeroIdx i
    · have hz : Ed i = 0 := by
        apply Subtype.ext
        rw [val_Ed, ← h, sub_self] <;> rfl
      simpa only [hz] using P.zero_mem
    · have hz : Ed (zeroIdx i) = 0 := by
        apply Subtype.ext
        rw [val_Ed, zeroIdx_eq (zeroIdx i) i, sub_self] <;> rfl
      have hb := lie_Eoff_Eoff h
      rw [hz, sub_zero] at hb
      rw [← hb]
      exact P.lie_mem (ho i (zeroIdx i)) (ho (zeroIdx i) i)
  apply eq_top_iff.mpr
  intro X _
  rw [decomp X]
  exact P.add_mem
    (P.toSubmodule.sum_mem fun i _ => P.toSubmodule.sum_mem fun j _ => P.smul_mem _ (ho i j))
    (P.toSubmodule.sum_mem fun i _ => P.smul_mem _ (hd i))

section LieAction

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
  (π : sl (Fin n) ℂ →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- Stability under the elementary root directions implies stability under the full
special linear Lie algebra. -/
theorem sl_stable_of_single (U : Submodule ℂ V)
    (h : ∀ i j (hij : i ≠ j) v, v ∈ U → π (single i j hij 1) v ∈ U) :
    ∀ X v, v ∈ U → π X v ∈ U := by
  let P : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
    { carrier := {X | ∀ v ∈ U, π X v ∈ U}
      zero_mem' := fun v _ => by simpa using U.zero_mem
      add_mem' := by
        intro X Y hX hY v hv
        simpa only [map_add, LinearMap.add_apply] using U.add_mem (hX v hv) (hY v hv)
      smul_mem' := by
        intro a X hX v hv
        simpa only [map_smul, LinearMap.smul_apply] using U.smul_mem a (hX v hv)
      lie_mem' := by
        intro X Y hX hY v hv
        rw [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
          Module.End.mul_apply, Module.End.mul_apply]
        exact U.sub_mem (hX _ (hY _ hv)) (hY _ (hX _ hv)) }
  have ht := sl_lieSubalgebra_eq_top_of_single P h
  intro X
  have hX : X ∈ P := by
    rw [ht]
    exact LieSubalgebra.mem_top X
  exact hX

/-- An endomorphism commuting with the root operators commutes with the full special linear
Lie action. -/
theorem sl_commute_of_single (T : Module.End ℂ V)
    (h : ∀ i j (hij : i ≠ j) v, T (π (single i j hij 1) v) = π (single i j hij 1) (T v)) :
    ∀ X v, T (π X v) = π X (T v) := by
  let P : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
    { carrier := {X | ∀ v, T (π X v) = π X (T v)}
      zero_mem' := fun _ => by simp
      add_mem' := by
        intro X Y hX hY v
        change ∀ v, T (π X v) = π X (T v) at hX
        change ∀ v, T (π Y v) = π Y (T v) at hY
        simp only [map_add, LinearMap.add_apply, hX, hY]
      smul_mem' := by
        intro c X hX v
        change ∀ v, T (π X v) = π X (T v) at hX
        simp only [map_smul, LinearMap.smul_apply, hX]
      lie_mem' := by
        intro X Y hX hY v
        change ∀ v, T (π X v) = π X (T v) at hX
        change ∀ v, T (π Y v) = π Y (T v) at hY
        simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
          Module.End.mul_apply, map_sub, hX, hY] }
  have ht := sl_lieSubalgebra_eq_top_of_single P h
  intro X
  have hX : X ∈ P := by
    rw [ht]
    exact LieSubalgebra.mem_top X
  exact hX

end LieAction

end Langlands.Archimedean
