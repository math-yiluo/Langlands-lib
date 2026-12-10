import Batteries.Tactic.OpenPrivate
import Langlands.Algebra.PadicLatticeDescent
import Mathlib.Algebra.Module.Lattice
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Integer lattices after completion at almost all primes -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Algebra.PadicLattice

export private padicSpan_isLattice from Langlands.Algebra.PadicLatticeDescent

section Multiples

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Every vector has a positive integer multiple in a full lattice. -/
theorem exists_nsmul_mem_of_isLattice (L : Submodule ℤ V) [Submodule.IsLattice ℚ L] (x : V) :
    ∃ d : ℕ, 0 < d ∧ d • x ∈ L := by
  have hx : x ∈ Submodule.span ℚ (L : Set V) := by
    rw [Submodule.IsLattice.span_eq_top (A := ℚ)]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy => exact ⟨1, one_pos, by rw [one_smul]; exact hy⟩
  | zero => exact ⟨1, one_pos, by rw [smul_zero]; exact L.zero_mem⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha, hya⟩ := hy
    obtain ⟨b, hb, hzb⟩ := hz
    refine ⟨a * b, Nat.mul_pos ha hb, ?_⟩
    rw [smul_add]
    refine L.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]
      exact nsmul_mem hya b
    · rw [mul_smul]
      exact nsmul_mem hzb a
  | smul q y _ hy =>
    obtain ⟨a, ha, hya⟩ := hy
    refine ⟨q.den * a, Nat.mul_pos q.den_pos ha, ?_⟩
    have h : (q.den * a) • (q • y) = q.num • (a • y) := calc
      (q.den * a) • (q • y) = ((q.den * a : ℕ) : ℚ) • (q • y) :=
        (Nat.cast_smul_eq_nsmul ℚ _ _).symm
      _ = (((q.den * a : ℕ) : ℚ) * q) • y := smul_smul _ _ _
      _ = ((q.num : ℚ) * (a : ℚ)) • y := by
        congr 1
        rw [Nat.cast_mul, mul_assoc, mul_comm (a : ℚ) q, ← mul_assoc, Rat.den_mul_eq_num]
      _ = (q.num : ℚ) • ((a : ℚ) • y) := (smul_smul _ _ _).symm
      _ = q.num • (a • y) := by rw [Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul]
    rw [h]
    exact zsmul_mem hya q.num

/-- A finitely generated submodule has a common positive integer multiple inside a full
lattice. -/
theorem exists_nsmul_le_of_fg (L : Submodule ℤ V) [Submodule.IsLattice ℚ L] {M : Submodule ℤ V}
    (hM : M.FG) : ∃ d : ℕ, 0 < d ∧ ∀ x ∈ M, d • x ∈ L := by
  classical
  obtain ⟨s, rfl⟩ := hM
  choose d hd hdx using fun x => exists_nsmul_mem_of_isLattice L x
  refine ⟨∏ x ∈ s, d x, Finset.prod_pos fun x _ => hd x, fun y hy => ?_⟩
  induction hy using Submodule.span_induction with
  | mem x hx =>
    rw [← Finset.mul_prod_erase s d hx, mul_comm, mul_smul]
    exact nsmul_mem (hdx x) _
  | zero => rw [smul_zero]; exact L.zero_mem
  | add y z _ _ hy hz => rw [smul_add]; exact L.add_mem hy hz
  | smul r y _ hy => rw [smul_comm]; exact L.smul_mem r hy

end Multiples

section Comparison

variable (ℓ : ℕ) [Fact ℓ.Prime] {V W : Type*}
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W]
    [Module ℚ_[ℓ] W] [Module ℤ_[ℓ] W] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] W]
    [Module ℚ W] [IsScalarTower ℚ ℚ_[ℓ] W]
    (f : V →ₗ[ℚ] W)

omit [Module ℚ_[ℓ] W] [IsScalarTower ℤ_[ℓ] ℚ_[ℓ] W] [IsScalarTower ℚ ℚ_[ℓ] W] in
/-- If a positive integer `d` prime to `ℓ` carries `N` into `M`, then the `ℤ_ℓ`-span of `N`
lies in that of `M`. -/
theorem padicSpan_le_of_nsmul_le {M N : Submodule ℤ V} (d : ℕ) (hd : ¬ ℓ ∣ d)
    (h : ∀ x ∈ N, d • x ∈ M) : padicSpan ℓ f N ≤ padicSpan ℓ f M := by
  have hu : IsUnit (d : ℤ_[ℓ]) := PadicInt.isUnit_iff.mpr
    (PadicInt.norm_natCast_eq_one_iff.mpr
      ((Nat.Prime.coprime_iff_not_dvd (Fact.out : ℓ.Prime)).mpr hd))
  rw [padicSpan, Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  have hfx : f x = (↑hu.unit⁻¹ : ℤ_[ℓ]) • f (d • x) := by
    rw [map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ_[ℓ], smul_smul, hu.val_inv_mul, one_smul]
  rw [SetLike.mem_coe, hfx]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d • x, h x hx, rfl⟩)

end Comparison

section SelfDual

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

local notation "ι[" ℓ "]" => TensorProduct.mk ℚ ℚ_[ℓ] V 1

/-- The image of `V` spans its scalar extension. -/
theorem span_range_tensorMk (ℓ : ℕ) [Fact ℓ.Prime] :
    Submodule.span ℚ_[ℓ] (Set.range (ι[ℓ])) = ⊤ := by
  rw [eq_top_iff]
  rintro y -
  induction y using TensorProduct.inductionOn with
  | tmul c a =>
    have h : c ⊗ₜ[ℚ] a = c • ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] a) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨a, rfl⟩)
  | add y z hy hz => exact Submodule.add_mem _ hy hz

/-- A rational form that is integral on a lattice is `ℤ_ℓ`-integral on its `ℤ_ℓ`-span. -/
theorem baseChange_mem_range_of_mem_padicSpan (ℓ : ℕ) [Fact ℓ.Prime]
    (ψ : LinearMap.BilinForm ℚ V) (L : Submodule ℤ V)
    (hint : ∀ x ∈ L, ∀ y ∈ L, ψ x y ∈ (algebraMap ℤ ℚ).range)
    {y z : ℚ_[ℓ] ⊗[ℚ] V} (hy : y ∈ padicSpan ℓ (ι[ℓ]) L) (hz : z ∈ padicSpan ℓ (ι[ℓ]) L) :
    ψ.baseChange ℚ_[ℓ] y z ∈ (algebraMap ℤ_[ℓ] ℚ_[ℓ]).range := by
  have hsmul (r : ℤ_[ℓ]) (w : ℚ_[ℓ] ⊗[ℚ] V) : r • w = (algebraMap ℤ_[ℓ] ℚ_[ℓ] r) • w :=
    (algebraMap_smul ℚ_[ℓ] r w).symm
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨c, hc, rfl⟩ := hz
      obtain ⟨m, hm⟩ := hint a ha c hc
      refine ⟨m, ?_⟩
      change _ = ψ.baseChange ℚ_[ℓ] ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] a) ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] c)
      rw [LinearMap.BilinForm.baseChange_tmul, ← hm, mul_one, algebraMap_int_eq,
        eq_intCast, Int.cast_smul_eq_zsmul, zsmul_eq_mul, mul_one, map_intCast]
    | zero => rw [map_zero]; exact Subring.zero_mem _
    | add z w _ _ hz hw => rw [map_add]; exact Subring.add_mem _ hz hw
    | smul r z _ hz =>
      rw [hsmul, map_smul, smul_eq_mul]
      exact Subring.mul_mem _ ⟨r, rfl⟩ hz
  | zero => rw [map_zero, LinearMap.zero_apply]; exact Subring.zero_mem _
  | add y w _ _ hy hw => rw [map_add, LinearMap.add_apply]; exact Subring.add_mem _ hy hw
  | smul r y _ hy =>
    rw [hsmul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact Subring.mul_mem _ ⟨r, rfl⟩ hy

/-- **Self-duality at almost all primes.** If a nondegenerate rational form is integral on a
full lattice `L`, then for every prime `ℓ` outside a finite set the `ℤ_ℓ`-span of `L` is
self-dual for the base-changed form. -/
theorem exists_padicSpan_selfDual [FiniteDimensional ℚ V] (ψ : LinearMap.BilinForm ℚ V)
    (hψ : ψ.Nondegenerate) (L : Submodule ℤ V) [Submodule.IsLattice ℚ L]
    (hint : ∀ x ∈ L, ∀ y ∈ L, ψ x y ∈ (algebraMap ℤ ℚ).range) :
    ∃ d : ℕ, 0 < d ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime], ¬ ℓ ∣ d → ∀ y : ℚ_[ℓ] ⊗[ℚ] V,
      y ∈ padicSpan ℓ (ι[ℓ]) L ↔ ∀ z ∈ padicSpan ℓ (ι[ℓ]) L,
        ψ.baseChange ℚ_[ℓ] y z ∈ (algebraMap ℤ_[ℓ] ℚ_[ℓ]).range := by
  classical
  let e := Module.Free.chooseBasis ℤ L
  let e' := e.extendOfIsLattice ℚ
  let b := ψ.dualBasis hψ e'
  obtain ⟨d, hd, hdL⟩ := exists_nsmul_le_of_fg L
    (M := Submodule.span ℤ (Set.range b)) (Submodule.fg_span (Set.finite_range b))
  refine ⟨d, hd, fun ℓ _ hℓ y => ⟨fun hy z hz =>
    baseChange_mem_range_of_mem_padicSpan ℓ ψ L hint hy hz, fun h => ?_⟩⟩
  have hcoord (k : Module.Free.ChooseBasisIndex ℤ L) (w : ℚ_[ℓ] ⊗[ℚ] V) :
      (b.baseChange ℚ_[ℓ]).repr w k = ψ.baseChange ℚ_[ℓ] w ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] e' k) := by
    induction w using TensorProduct.inductionOn with
    | tmul c a =>
      rw [Module.Basis.baseChange_repr_tmul, LinearMap.BilinForm.dualBasis_repr_apply,
        LinearMap.BilinForm.baseChange_tmul, mul_one]
    | add w w' hw hw' =>
      rw [map_add, map_add, LinearMap.add_apply, Finsupp.add_apply, hw, hw']
  have hmem : y ∈ Submodule.span ℤ_[ℓ] (Set.range (b.baseChange ℚ_[ℓ])) := by
    rw [Module.Basis.mem_span_iff_repr_mem]
    intro k
    rw [hcoord]
    obtain ⟨c, hc⟩ := h _ (Submodule.subset_span ⟨e' k, by
      rw [Module.Basis.extendOfIsLattice_apply]
      exact (e k).2, rfl⟩)
    exact ⟨c, hc⟩
  apply padicSpan_le_of_nsmul_le ℓ (ι[ℓ]) d hℓ hdL
  refine Submodule.span_mono ?_ hmem
  rintro _ ⟨k, rfl⟩
  exact ⟨b k, Submodule.subset_span ⟨k, rfl⟩, by
    rw [Module.Basis.baseChange_apply]
    rfl⟩

end SelfDual

end Langlands.Algebra.PadicLattice
