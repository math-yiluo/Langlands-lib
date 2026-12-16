import Langlands.Ngo.Nonstandard.CharacterLattices
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! # Comparing the character lattice indices with the p-adic spans -/

noncomputable section

open scoped TensorProduct
open Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard

variable {V : Type*} [AddCommGroup V] {p : ℕ} [hp : Fact p.Prime]

/-- A finitely generated quotient killed elementwise by prime-to-`p` integers
is finite of order prime to `p`. -/
private theorem not_dvd_relIndex (L K : AddSubgroup V) [AddGroup.FG K]
    (h : ∀ x ∈ K, ∃ n : ℕ, ¬ p ∣ n ∧ n • x ∈ L) : ¬ p ∣ L.relIndex K := by
  let Q := K ⧸ L.addSubgroupOf K
  have kill (q : Q) : ∃ n : ℕ, ¬ p ∣ n ∧ n • q = 0 := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    obtain ⟨n, hn, hx⟩ := h x x.property
    refine ⟨n, hn, ?_⟩
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff]
    exact hx
  have : Finite Q := by
    apply AddCommGroup.finite_of_fg_isAddTorsion
    intro q
    obtain ⟨n, hn, hq⟩ := kill q
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n, Nat.pos_of_ne_zero (fun e => hn (e ▸ dvd_zero p)), hq⟩
  intro hd
  obtain ⟨q, hq⟩ := exists_prime_addOrderOf_dvd_card' (G := Q) p hd
  obtain ⟨n, hn, hz⟩ := kill q
  exact hn (hq ▸ addOrderOf_dvd_of_nsmul_eq_zero hz)

variable [Module ℚ V] {M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- An integral basis transported to the ambient space has p-integral coordinates
on the p-adic span of the lattice. -/
private theorem coord_coprime {ι : Type*} (b : Module.Basis ι ℤ M)
    (e : (ℚ ⊗[ℤ] M) ≃ₗ[ℚ] V) (x : V)
    (hx : (1 : ℚ_[p]) ⊗ₜ[ℚ] x ∈ Submodule.span ℤ_[p]
      (Set.range fun m => (1 : ℚ_[p]) ⊗ₜ[ℚ] e (ratMap M m))) (i : ι) :
    p.Coprime (((b.baseChange ℚ).map e).repr x i).den := by
  let c := (b.baseChange ℚ).map e
  let π := ((c.baseChange ℚ_[p]).coord i).restrictScalars ℤ_[p]
  let Z := LinearMap.range (Algebra.linearMap ℤ_[p] ℚ_[p])
  have hmem : Submodule.span ℤ_[p]
      (Set.range fun m => (1 : ℚ_[p]) ⊗ₜ[ℚ] e (ratMap M m)) ≤ Z.comap π := by
    apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    refine ⟨(b.repr m i : ℤ_[p]), ?_⟩
    have hm : ratMap M m = (1 : ℚ) ⊗ₜ[ℤ] m := rfl
    simp [π, c, Module.Basis.map_repr, hm, Rat.smul_one_eq_cast]
  obtain ⟨z, hz⟩ := hmem hx
  change (z : ℚ_[p]) = (c.baseChange ℚ_[p]).repr (1 ⊗ₜ[ℚ] x) i at hz
  rw [Module.Basis.baseChange_repr_tmul, Rat.smul_one_eq_cast] at hz
  apply PadicInt.norm_natCast_eq_one_iff.mp
  apply PadicInt.isUnit_iff.mp
  apply PadicInt.isUnit_den
  rw [← hz]
  exact z.property

variable [Module.Free ℤ M] [Module.Finite ℤ M] [Module.Finite ℤ N]

/-- Clear the denominators of all coordinates of one rational vector at once. -/
private theorem clear_of_mem_span (f : M →+ V) (e : (ℚ ⊗[ℤ] M) ≃ₗ[ℚ] V)
    (hf : ∀ m, f m = e (ratMap M m)) (x : V)
    (hx : (1 : ℚ_[p]) ⊗ₜ[ℚ] x ∈ Submodule.span ℤ_[p]
      (Set.range fun m => (1 : ℚ_[p]) ⊗ₜ[ℚ] f m)) :
    ∃ n : ℕ, ¬ p ∣ n ∧ n • x ∈ f.range := by
  classical
  let b := Module.Free.chooseBasis ℤ M
  let c := (b.baseChange ℚ).map e
  let d := fun i => (c.repr x i).den
  let n := ∏ i, d i
  refine ⟨n, hp.out.coprime_iff_not_dvd.mp ?_, ?_⟩
  · simp only [hf] at hx
    exact Nat.coprime_prod_right_iff.mpr fun i _ => coord_coprime b e x hx i
  · rw [← c.sum_repr x, Finset.smul_sum]
    apply f.range.sum_mem
    intro i hi
    obtain ⟨k, hk⟩ : d i ∣ n := Finset.dvd_prod_of_mem d hi
    rw [hk, mul_comm, mul_smul]
    apply f.range.nsmul_mem
    change (c.repr x i).den • (c.repr x i • c i) ∈ f.range
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Rat.den_mul_eq_num,
      Int.cast_smul_eq_zsmul]
    apply f.range.zsmul_mem
    refine ⟨b i, ?_⟩
    rw [hf]
    simp only [c, Module.Basis.map_apply, Module.Basis.baseChange_apply]
    rfl

/-- The index in the image of `g` detects inclusion of its p-adic span in
that of `f`, where `f` identifies `M` with a full lattice. -/
private theorem index_iff_span_le (f : M →+ V) (g : N →+ V)
    (e : (ℚ ⊗[ℤ] M) ≃ₗ[ℚ] V) (hf : ∀ m, f m = e (ratMap M m)) (p : ℕ) [hp : Fact p.Prime] :
    (¬ p ∣ f.range.relIndex g.range) ↔
      Submodule.span ℤ_[p] (Set.range fun y => (1 : ℚ_[p]) ⊗ₜ[ℚ] g y) ≤
      Submodule.span ℤ_[p] (Set.range fun x => (1 : ℚ_[p]) ⊗ₜ[ℚ] f x) := by
  constructor
  · intro hd
    have hu : IsUnit (f.range.relIndex g.range : ℤ_[p]) :=
      PadicInt.isUnit_iff.mpr (PadicInt.norm_natCast_eq_one_iff.mpr
        (hp.out.coprime_iff_not_dvd.mpr hd))
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := f.range.nsmul_relIndex_mem (show g y ∈ g.range from ⟨y, rfl⟩)
    apply (Submodule.smul_mem_iff_of_isUnit _ hu).mp
    rw [Nat.cast_smul_eq_nsmul]
    apply Submodule.subset_span
    refine ⟨x, ?_⟩
    dsimp only
    rw [hx]
    exact map_nsmul (TensorProduct.mk ℚ ℚ_[p] V 1) _ _
  · intro h
    have : AddGroup.FG N := Module.Finite.iff_addGroup_fg.mp inferInstance
    have : AddGroup.FG g.range := AddGroup.fg_of_surjective g.rangeRestrict_surjective
    apply not_dvd_relIndex
    rintro _ ⟨y, rfl⟩
    exact clear_of_mem_span f e hf (g y) (h (Submodule.subset_span ⟨y, rfl⟩))

/-- Ngô's two prime-to-`p` index conditions give precisely the lattice
compatibility of Halleck-Dubé at `p`. -/
theorem padicComparison {A B : BasedDatum} (ψ : Isogeny A B) (p : ℕ) [hp : Fact p.Prime] :
    PadicComparisonStatement ψ p := by
  let f := (ratMap A.X).toAddMonoidHom
  let g := ψ.pull.toLinearMap.toAddMonoidHom.comp (ratMap B.X).toAddMonoidHom
  have h₁ := index_iff_span_le g f ψ.pull (fun _ => rfl) p
  have h₂ := index_iff_span_le f g (LinearEquiv.refl ℚ A.XQ) (fun _ => rfl) p
  constructor
  · rintro ⟨_, hd₁, hd₂⟩
    exact le_antisymm (h₂.mp hd₂) (h₁.mp hd₁)
  · intro h
    exact ⟨hp.out, h₁.mpr (le_of_eq h.symm), h₂.mpr (le_of_eq h)⟩

end Langlands.Ngo.Nonstandard
