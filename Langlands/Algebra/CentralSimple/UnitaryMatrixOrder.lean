import Langlands.Shimura.Unitary.HermitianCongruence
import Mathlib.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Stable lattices and normalizers of matrix orders -/

noncomputable section

open Module Matrix

namespace Langlands.CentralSimple.UnitaryMatrixOrder

variable {L : Type*} [Field L] {d : ℕ}

/-- An entrywise integral matrix has integral determinant. -/
theorem det_mem (O : Subring L) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Matrix ι ι L) (hX : ∀ i j, X i j ∈ O) : X.det ∈ O := by
  let X₀ : Matrix ι ι O := fun i j => ⟨X i j, hX i j⟩
  have h : O.subtype X₀.det = X.det := O.subtype.map_det X₀
  rw [← h]
  exact X₀.det.property

section StableLattice

variable (O : ValuationSubring L) [IsPrincipalIdealRing O] [IsFractionRing O L]
variable {ι : Type*} [Fintype ι]

set_option maxHeartbeats 500000 in
/-- A finite family of matrices whose products are integral combinations of the family
preserves a full lattice. In a basis of that lattice each matrix is integral. -/
theorem exists_integral_basisChange (A : ι → Matrix (Fin d) (Fin d) L)
    (hA : ∀ i j, ∃ a : ι → O, A i * A j = ∑ k, (a k : L) • A k) :
    ∃ P : (Matrix (Fin d) (Fin d) L)ˣ,
      ∀ i r s, ((↑P⁻¹ : Matrix (Fin d) (Fin d) L) * A i * (↑P : Matrix (Fin d) (Fin d) L)) r s ∈ O := by
  classical
  let e : Fin d → Fin d → L := fun j => Pi.single j 1
  let g : Fin d ⊕ (ι × Fin d) → Fin d → L :=
    Sum.elim e (fun p => A p.1 *ᵥ e p.2)
  let Λ : Submodule O (Fin d → L) := Submodule.span O (Set.range g)
  have hg (s) : g s ∈ Λ := Submodule.subset_span (Set.mem_range_self s)
  let : Submodule.IsLattice L Λ :=
    ⟨Submodule.fg_span (Set.finite_range _), by
      rw [eq_top_iff, ← (Pi.basisFun L (Fin d)).span_eq]
      apply Submodule.span_mono
      rintro _ ⟨j, rfl⟩
      rw [Pi.basisFun_apply]
      exact hg (.inl j)⟩
  have stable (i : ι) (x : Fin d → L) (hx : x ∈ Λ) : A i *ᵥ x ∈ Λ := by
    refine Submodule.span_induction (p := fun x _ => A i *ᵥ x ∈ Λ) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨j | ⟨j, s⟩, rfl⟩
      · exact hg (.inr (i, j))
      · change A i *ᵥ (A j *ᵥ e s) ∈ Λ
        obtain ⟨a, ha⟩ := hA i j
        rw [Matrix.mulVec_mulVec, ha, Matrix.sum_mulVec]
        simp only [Matrix.smul_mulVec]
        exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem Λ (a k) (hg (.inr (k, s)))
    · simpa only [Matrix.mulVec_zero] using Λ.zero_mem
    · intro x y _ _ hx hy
      rw [Matrix.mulVec_add]
      exact Λ.add_mem hx hy
    · intro a x _ hx
      rw [Matrix.mulVec_smul]
      exact Λ.smul_mem a hx
  let b := Module.finBasisOfFinrankEq O Λ (by
    rw [Submodule.IsLattice.finrank_of_pi L Λ, Fintype.card_fin])
  let bL := b.extendOfIsLattice L
  let f := (Pi.basisFun L (Fin d)).equiv bL (Equiv.refl _)
  let Q := LinearMap.GeneralLinearGroup.ofLinearEquiv f
  let P := Units.map LinearMap.toMatrixAlgEquiv'.toMonoidHom Q
  have hP (x : Fin d → L) : (P : Matrix (Fin d) (Fin d) L) *ᵥ x = f x :=
    LinearMap.toMatrix'_mulVec _ x
  have hPinv (x : Fin d → L) : (↑P⁻¹ : Matrix (Fin d) (Fin d) L) *ᵥ x = f.symm x :=
    LinearMap.toMatrix'_mulVec _ x
  have hfb (j : Fin d) : f (e j) = bL j := by
    simpa only [Pi.basisFun_apply, Equiv.refl_apply] using
      (Module.Basis.equiv_apply (Pi.basisFun L (Fin d)) j bL (Equiv.refl _))
  have hfcoord (x : Λ) (r : Fin d) : f.symm (x : Fin d → L) r = (b.repr x r : L) := by
    have h' : f.symm (x : Fin d → L) = ∑ j, (b.repr x j : L) • e j := by
      apply f.injective
      rw [LinearEquiv.apply_symm_apply, map_sum]
      have hsum := congrArg (fun y : Λ => (y : Fin d → L)) (b.sum_repr x)
      simp only [Submodule.coe_sum] at hsum
      rw [← hsum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hfb]
      change (b.repr x j • b j : Λ).1 = (b.repr x j : L) • b.extendOfIsLattice L j
      rw [Basis.extendOfIsLattice_apply]
      rfl
    rw [h', Finset.sum_apply]
    simp [e, Pi.single_apply]
  refine ⟨P, fun i r s => ?_⟩
  have hcolumn : ((↑P⁻¹ : Matrix (Fin d) (Fin d) L) * A i * (P : Matrix (Fin d) (Fin d) L)) r s =
      (f.symm (A i *ᵥ bL s)) r := by
    let C : Matrix (Fin d) (Fin d) L :=
      (↑P⁻¹ : Matrix (Fin d) (Fin d) L) * A i * (P : Matrix (Fin d) (Fin d) L)
    calc
      C r s = (C *ᵥ e s) r := (congrFun (Matrix.mulVec_single_one C s) r).symm
      _ = (f.symm (A i *ᵥ bL s)) r := by
        dsimp only [C]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hP, hfb, hPinv]
  have hx : A i *ᵥ bL s ∈ Λ := by
    change A i *ᵥ b.extendOfIsLattice L s ∈ Λ
    rw [Basis.extendOfIsLattice_apply]
    exact stable i _ (b s).property
  rw [hcolumn, hfcoord ⟨_, hx⟩ r]
  exact (b.repr ⟨_, hx⟩ r).property

end StableLattice

section Normalizer

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation L Γ)

/-- If conjugation by `H` preserves the integrality of the matrix units, the value of
its determinant is the `d`-th power of the value of one of its nonzero entries. -/
theorem exists_det_valuation_eq_pow [Nonempty (Fin d)]
    (H : (Matrix (Fin d) (Fin d) L)ˣ)
    (hint : ∀ i j r s,
      v (((↑H⁻¹ : Matrix (Fin d) (Fin d) L) * Matrix.single i j (1 : L) *
        (H : Matrix (Fin d) (Fin d) L) : Matrix (Fin d) (Fin d) L) r s) ≤ 1) :
    ∃ a : L, a ≠ 0 ∧ v (H : Matrix (Fin d) (Fin d) L).det = v a ^ d := by
  classical
  obtain ⟨⟨i, j⟩, _, hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin d × Fin d))
    (fun p => v ((H : Matrix (Fin d) (Fin d) L) p.1 p.2)) Finset.univ_nonempty
  let a := (H : Matrix (Fin d) (Fin d) L) i j
  have ha : a ≠ 0 := by
    intro hz
    apply H.ne_zero
    apply Matrix.ext
    intro r s
    have h := hmax (r, s) (Finset.mem_univ _)
    change v ((H : Matrix (Fin d) (Fin d) L) r s) ≤ v a at h
    rw [hz, map_zero, le_zero_iff] at h
    exact (Valuation.zero_iff v).mp h
  let X := a⁻¹ • (H : Matrix (Fin d) (Fin d) L)
  let Y := a • (↑H⁻¹ : Matrix (Fin d) (Fin d) L)
  have hX (r s) : X r s ∈ v.valuationSubring := by
    change v (a⁻¹ * (H : Matrix (Fin d) (Fin d) L) r s) ≤ 1
    rw [map_mul, map_inv₀, inv_mul_le_one₀ (pos_iff_ne_zero.mpr
      (fun hv => ha ((Valuation.zero_iff v).mp hv)))]
    exact hmax (r, s) (Finset.mem_univ _)
  have hY (r s) : Y r s ∈ v.valuationSubring := by
    have hconj : (Y * Matrix.single s i (1 : L) * X : Matrix (Fin d) (Fin d) L) =
        (↑H⁻¹ : Matrix (Fin d) (Fin d) L) * Matrix.single s i (1 : L) *
          (H : Matrix (Fin d) (Fin d) L) := by
      rw [show Y = a • (↑H⁻¹ : Matrix (Fin d) (Fin d) L) from rfl,
        show X = a⁻¹ • (H : Matrix (Fin d) (Fin d) L) from rfl,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ ha, one_smul]
    have hentry : (Y * Matrix.single s i (1 : L) * X : Matrix (Fin d) (Fin d) L) r j = Y r s := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single s]
      · rw [Matrix.single_mul_apply_same]
        change Y r s * (1 * (a⁻¹ * a)) = Y r s
        rw [inv_mul_cancel₀ ha, one_mul, mul_one]
      · intro t _ ht
        rw [Matrix.single_mul_apply_of_ne 1 s i t j ht X, mul_zero]
      · simp
    change v (Y r s) ≤ 1
    rw [← hentry, hconj]
    exact hint s i r j
  have hYX : Y * X = 1 := by
    dsimp only [Y, X]
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ ha, one_smul, Units.inv_mul]
  have hvalX : v X.det = 1 := by
    have h₁ : v X.det ≤ 1 := det_mem v.valuationSubring.toSubring X hX
    have h₂ : v Y.det ≤ 1 := det_mem v.valuationSubring.toSubring Y hY
    have hmul : v Y.det * v X.det = 1 := by
      rw [← map_mul, ← Matrix.det_mul, hYX, Matrix.det_one, map_one]
    exact le_antisymm h₁ (by
      simpa only [hmul, one_mul] using mul_le_mul_of_nonneg_right h₂ (zero_le : 0 ≤ v X.det))
  refine ⟨a, ha, ?_⟩
  have hHX : a • X = (H : Matrix (Fin d) (Fin d) L) := by
    rw [show X = a⁻¹ • (H : Matrix (Fin d) (Fin d) L) from rfl,
      smul_smul, mul_inv_cancel₀ ha, one_smul]
  rw [← hHX, Matrix.det_smul, Fintype.card_fin, map_mul, map_pow, hvalX, mul_one]

end Normalizer

end Langlands.CentralSimple.UnitaryMatrixOrder
