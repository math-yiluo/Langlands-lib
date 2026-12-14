import Langlands.BaseChange.Unitary.LangMatrixLift
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing
import Mathlib.RingTheory.WittVector.Frobenius

/-! # Fixed generators over Witt vectors -/

noncomputable section

namespace Langlands.WittSemilinear

open IsLocalRing Matrix BaseChange.Unitary

variable {ι : Type} [Fintype ι] [DecidableEq ι]

section Generators

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- Matrix change of a finite family of module elements. -/
def changeFamily (A : Matrix ι ι R) (v : ι → M) : ι → M :=
  fun i => ∑ j, A i j • v j

omit [DecidableEq ι] in
theorem changeFamily_mul (A B : Matrix ι ι R) (v : ι → M) :
    changeFamily (A*B) v = changeFamily A (changeFamily B v) := by
  ext i
  simp only [changeFamily, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

@[simp] theorem changeFamily_one (v : ι → M) : changeFamily (1 : Matrix ι ι R) v = v := by
  ext i
  simp [changeFamily, Matrix.one_apply, ite_smul]

omit [DecidableEq ι] in
theorem exists_changeFamily (v w : ι → M) (h : Submodule.span R (Set.range v) = ⊤) :
    ∃ A : Matrix ι ι R, changeFamily A v = w := by
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun R).mp
    (show w i ∈ Submodule.span R (Set.range v) by rw [h]; trivial)
  exact ⟨Matrix.of a, funext ha⟩

private def enlarged (A B : Matrix ι ι R) : GL (ι ⊕ ι) R where
  val := fromBlocks A 1 (1-B*A) (-B)
  inv := fromBlocks B 1 (1-A*B) (-A)
  val_inv := by
    rw [fromBlocks_multiply]
    convert (fromBlocks_one (l := ι) (m := ι) (α := R)) using 2 <;> noncomm_ring
  inv_val := by
    rw [fromBlocks_multiply]
    convert (fromBlocks_one (l := ι) (m := ι) (α := R)) using 2 <;> noncomm_ring

private theorem enlarged_apply (A B : Matrix ι ι R) (v w : ι → M)
    (ha : changeFamily A v = w) (hb : changeFamily B w = v) :
    changeFamily (enlarged A B).val (Sum.elim v 0) = Sum.elim w 0 := by
  have he : changeFamily (1-B*A) v = 0 := by
    have hs : changeFamily (1-B*A) v = changeFamily (1 : Matrix ι ι R) v - changeFamily (B*A) v := by
      ext i
      simp [Matrix.one_apply, ite_smul, changeFamily, sub_smul, Finset.sum_sub_distrib]
    rw [hs, changeFamily_one, changeFamily_mul, ha, hb, sub_self]
  funext i
  cases i with
  | inl i => simpa [changeFamily, enlarged, Fintype.sum_sum_type] using congrFun ha i
  | inr i => simpa [changeFamily, enlarged, Fintype.sum_sum_type] using congrFun he i

end Generators

variable {p : ℕ} [Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "σ" => WittVector.frobeniusEquiv p k

theorem exists_matrix [IsAlgClosed k] (A : GL ι W) :
    ∃ Y : GL ι W, (σ).toRingHom.mapMatrix Y.val = Y.val * A.val := by
  have hp := (WittVector.irreducible p (k := k)).maximalIdeal_eq
  let e : ResidueField W ≃+* k := (Ideal.quotEquivOfEq hp).trans WittVector.quotientPEquiv
  have he (x : W) : e (residue W x) = x.coeff 0 := rfl
  have : IsAlgClosed (ResidueField W) := IsAlgClosed.of_ringEquiv k _ e.symm
  have : CharP (ResidueField W) p := charP_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective p
  have : IsAdicComplete (maximalIdeal W) W := by rw [hp]; infer_instance
  have hr : (residue W).comp (σ).toRingHom =
      (langPowerMap (ResidueField W) p 1 (ResidueField W)).comp (residue W) := by
    ext x
    apply e.injective
    change e (residue W (WittVector.frobenius x)) = e (residue W x ^ p ^ 1)
    rw [map_pow, he, he, pow_one, WittVector.coeff_frobenius_charP]
  obtain ⟨Y,hY⟩ := langSurjective_lift_gl p 1 (by simpa using (Fact.out : p.Prime).two_le)
    hp (σ).toRingHom (map_natCast _ _) hr A
  exact ⟨Y, congrArg Units.val (inv_mul_eq_iff_eq_mul.mp hY)⟩

variable {M : Type*} [AddCommGroup M] [Module (WittVector p k) M]
  (V : M →ₛₗ[(WittVector.frobeniusEquiv p k).symm.toRingHom] M)

private theorem fixed_change [IsAlgClosed k] (v : ι → M) (A : GL ι W)
    (ha : changeFamily A.val v = V ∘ v) (i : ι) :
    v i ∈ Submodule.span W {x : M | V x = x} := by
  obtain ⟨Y,hY⟩ := exists_matrix A
  let X := Y * A
  have he : V ∘ changeFamily X.val v = changeFamily X.val v := by
    change V ∘ changeFamily (Y.val * A.val) v = changeFamily (Y.val * A.val) v
    conv_lhs => rw [← hY]
    conv_rhs => rw [changeFamily_mul, ha]
    funext j
    simp only [Function.comp_apply, changeFamily]
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_smulₛₗ]
    change (σ).symm ((σ) (Y.val j l)) • V (v l) = _
    rw [RingEquiv.symm_apply_apply]
  have hv : changeFamily X.inv (changeFamily X.val v) = v := by
    rw [← changeFamily_mul, X.inv_val, changeFamily_one]
  rw [← hv]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _
    (Submodule.subset_span (show V (changeFamily X.val v j) = changeFamily X.val v j from
      congrFun he j))

/-- Over an algebraically closed residue field a surjective inverse-Frobenius
semilinear map on a finite Witt module admits fixed generators. -/
theorem span_fixed [IsAlgClosed k] [Module.Finite W M] (hV : Function.Surjective V) :
    Submodule.span W {x : M | V x = x} = ⊤ := by
  obtain ⟨n,v,hv⟩ := Module.Finite.exists_fin (R := W) (M := M)
  have : RingHomSurjective (σ).symm.toRingHom := ⟨(σ).symm.surjective⟩
  have hw : Submodule.span W (Set.range (V ∘ v)) = ⊤ := by
    rw [Set.range_comp, ← Submodule.map_span, hv, Submodule.map_top, LinearMap.range_eq_top.mpr hV]
  obtain ⟨A,hA⟩ := exists_changeFamily v (V ∘ v) hv
  obtain ⟨B,hB⟩ := exists_changeFamily (V ∘ v) v hw
  have he : changeFamily (enlarged A B).val (Sum.elim v 0) = V ∘ (Sum.elim v 0) := by
    rw [enlarged_apply A B _ _ hA hB]
    funext i
    cases i with
    | inl => rfl
    | inr => exact (map_zero V).symm
  apply top_unique
  rw [← hv, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  exact fixed_change V _ _ he (Sum.inl i)

end Langlands.WittSemilinear
