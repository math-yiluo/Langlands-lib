import Langlands.Endoscopy.Weighted.TranslationLattice
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.FreeModule.PID

/-! # Translation lattices from integral valuations and norms -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.TranslationLattice

variable {A : Type*} [AddCommGroup A] [Module.Finite ℤ A]

/-- The order of the torsion subgroup of the cokernel of a lattice inclusion. -/
def torsionOrder (V : Submodule ℤ A) : ℕ :=
  Nat.card (Submodule.torsion ℤ (A ⧸ V))

theorem torsionOrder_pos (V : Submodule ℤ A) : 0 < torsionOrder V := by
  let : Finite (Submodule.torsion ℤ (A ⧸ V)) :=
    Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  exact Nat.card_pos

omit [Module.Finite ℤ A] in
theorem mem_of_nsmul_mem (V : Submodule ℤ A) {n : ℕ} (hn : 0 < n)
    (hc : Nat.Coprime n (torsionOrder V)) {x : A} (hx : n • x ∈ V) : x ∈ V := by
  have hz : n • V.mkQ x = 0 := by
    rw [← map_nsmul]
    exact (Submodule.Quotient.mk_eq_zero V).mpr hx
  have ht : V.mkQ x ∈ Submodule.torsion ℤ (A ⧸ V) := by
    refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩, ?_⟩
    change (n : ℤ) • V.mkQ x = 0
    exact_mod_cast hz
  let y : Submodule.torsion ℤ (A ⧸ V) := ⟨V.mkQ x, ht⟩
  have hy : n • y = 0 := Subtype.ext hz
  have ho : addOrderOf y = 1 := Nat.eq_one_of_dvd_coprimes hc
    (addOrderOf_dvd_of_nsmul_eq_zero hy) (addOrderOf_dvd_natCard y)
  exact (Submodule.Quotient.mk_eq_zero V).mp
    (congrArg Subtype.val (AddMonoid.addOrderOf_eq_one_iff.mp ho))

variable [Module.IsTorsionFree ℤ A]
  {R R' : Type*} [CommGroup R] [CommGroup R']
  (v : Additive R →ₗ[ℤ] A)

private def splitting : LinearMap.range v →ₗ[ℤ] Additive R :=
  Classical.choose (v.rangeRestrict.exists_rightInverse_of_surjective v.range_rangeRestrict)

private theorem splitting_spec (l : LinearMap.range v) : v (splitting v l) = l.val := by
  have h : v.rangeRestrict ∘ₗ splitting v = LinearMap.id :=
    Classical.choose_spec (v.rangeRestrict.exists_rightInverse_of_surjective v.range_rangeRestrict)
  exact congrArg Subtype.val (DFunLike.congr_fun h l)

/-- A section of the valuation map onto its actual image. -/
def sectionHom : Multiplicative (LinearMap.range v) →* R where
  toFun l := (splitting v l.toAdd).toMul
  map_one' := congrArg Additive.toMul (map_zero (splitting v))
  map_mul' l k := congrArg Additive.toMul (map_add (splitting v) l.toAdd k.toAdd)

theorem sectionHom_spec (l : Multiplicative (LinearMap.range v)) :
    v (Additive.ofMul (sectionHom v l)) = l.toAdd.val :=
  splitting_spec v l.toAdd

variable {G : Type*} [Group G] {H : Subgroup G} {T : Subgroup H}

private def ofSection (w : Additive R' →ₗ[ℤ] A) (j : R' ≃* H)
    (hk : ∀ x, j x ∈ T ↔ w (Additive.ofMul x) = 0)
    (s : Multiplicative (LinearMap.range v) →* R')
    (hs : ∀ l, w (Additive.ofMul (s l)) = l.toAdd.val)
    (hr : LinearMap.range w ≤ LinearMap.range v) :
    TranslationLattice T (Multiplicative (LinearMap.range v)) where
  ι := j.toMonoidHom.comp s
  disjoint l hl := by
    change j (s l) ∈ T at hl
    rw [hk, hs] at hl
    exact congrArg Multiplicative.ofAdd (show l.toAdd = 0 from Subtype.ext hl)
  cover h := by
    obtain ⟨x, rfl⟩ := j.surjective h
    let l := Multiplicative.ofAdd (⟨w (Additive.ofMul x), hr (LinearMap.mem_range_self w _)⟩ :
      LinearMap.range v)
    have ht : j ((s l)⁻¹ * x) ∈ T := by
      rw [hk]
      change w (-Additive.ofMul (s l) + Additive.ofMul x) = 0
      rw [map_add, map_neg, hs]
      exact neg_add_cancel _
    refine ⟨l, ⟨_, ht⟩, ?_⟩
    change j x = j (s l) * j ((s l)⁻¹ * x)
    rw [← map_mul, mul_inv_cancel_left]

/-- A complement to the kernel, in the chosen stabilizer coordinates. -/
def ofValuation (j : R ≃* H) (hk : ∀ x, j x ∈ T ↔ v (Additive.ofMul x) = 0) :
    TranslationLattice T (Multiplicative (LinearMap.range v)) :=
  ofSection v v j hk (sectionHom v) (sectionHom_spec v) le_rfl

/-- Use the same section over an extension. The norm condition places the
upper valuation image inside the lower one after multiplication by `n`. -/
def ofNorm (w : Additive R' →ₗ[ℤ] A) (j : R' ≃* H)
    (hk : ∀ x, j x ∈ T ↔ w (Additive.ofMul x) = 0)
    (i : R →* R') (hi : ∀ x, w (Additive.ofMul (i x)) = v (Additive.ofMul x))
    {n : ℕ} (hn : 0 < n) (hc : Nat.Coprime n (torsionOrder (LinearMap.range v)))
    (hN : ∀ x, n • w x ∈ LinearMap.range v) :
    TranslationLattice T (Multiplicative (LinearMap.range v)) :=
  ofSection v w j hk (i.comp (sectionHom v))
    (fun l => (hi _).trans (sectionHom_spec v l)) (by
      rintro _ ⟨x, rfl⟩
      exact mem_of_nsmul_mem _ hn hc (hN x))

end Langlands.Endoscopy.Weighted.TranslationLattice
