import Langlands.Shimura.PEL.HarrisKottwitzDualPeriodForm
import Langlands.Shimura.PEL.HarrisKottwitzCrystalIntegralDual
import Mathlib.LinearAlgebra.Basis.Submodule

/-! # Integral descent of the dual period lattice -/

noncomputable section
open scoped TensorProduct
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

attribute [local instance] invF invF'
set_option maxHeartbeats 800000

variable {W L I : Type} [CommRing W] [IsDomain W] [Field L] [Algebra W L]
    [IsFractionRing W L] [Fintype I] [DecidableEq I]

section
variable {V : Type} [AddCommGroup V] [Module W V] (b : Module.Basis I W V)
local notation "S" => L ⊗[W] V

omit [IsDomain W] [DecidableEq I] in
/-- The integral dual in period coordinates. -/
theorem dual_integral_iff (φ : Module.Dual L S) :
    (∃ l : Module.Dual W V, Module.Dual.baseChange L l = φ) ↔
    ∀ i, φ (b.baseChange L i) ∈ (algebraMap W L).range := by
  rw [dual_baseChange_iff]
  simp only [Module.Basis.baseChange_apply]
  refine ⟨fun h i => h (b i), fun h x => ?_⟩
  rw [← b.sum_repr x, TensorProduct.tmul_sum, map_sum]
  refine Subring.sum_mem _ fun i _ => ?_
  rw [TensorProduct.tmul_smul, ← algebraMap_smul L, map_smul, smul_eq_mul]
  exact Subring.mul_mem _ ⟨_,rfl⟩ (h i)

theorem dual_integral_span (φ : Module.Dual L S) :
    (∃ l : Module.Dual W V, Module.Dual.baseChange L l = φ) ↔
    φ ∈ Submodule.span W (Set.range (b.baseChange L).dualBasis) := by
  rw [dual_integral_iff b, Module.Basis.mem_span_iff_repr_mem]
  simp only [Module.Basis.dualBasis_repr]
  rfl

end

variable {J S O : Type} [Field J] [Algebra J L] [AddCommGroup S] [Module L S]
  [CommRing O] [IsDomain O] [Algebra O J] [IsFractionRing O J]
  [Algebra O L] [IsScalarTower O J L]
  {σ : L ≃+* L} (F : S ≃ₛₗ[σ.toRingHom] S) (π : S →ₗ[L] S) (r : ℕ)
  (hJ : ∀ a : J, σ^[r] (algebraMap J L a) = algebraMap J L a)
  (b : Module.Basis I L S) (hb : ∀ i, F^[r] (b i) = π (b i))
  (hfix : ∀ z, σ^[r] z = z → ∃ a : J, algebraMap J L a = z)
local notation "D" => fixedDual F π r hJ
local notation "B" => fixedBasis F π r hJ b hb hfix

/-- The lattice over the integers of the period field spanned by the descended dual basis. -/
def fixedLattice (O : Type) [CommRing O] [Algebra O J] [Algebra O L] [IsScalarTower O J L] :
    Submodule O D := Submodule.span O (Set.range B)

variable (hint : ∀ a : J, a ∈ Set.range (algebraMap O J) ↔
    algebraMap J L a ∈ (algebraMap W L).range)
local notation "Λ" => fixedLattice F π r hJ b hb hfix O

omit [IsDomain W] [IsFractionRing W L] in
include hint in
theorem mem_fixedLattice (x : D) : x ∈ Λ ↔ ∀ i, x.val (b i) ∈ (algebraMap W L).range := by
  rw [fixedLattice, (B).mem_span_iff_repr_mem O x]
  simp only [hint, fixedBasis_repr]

section
variable {V : Type} [AddCommGroup V] [Module W V]
local notation "T" => L ⊗[W] V
variable (G : (L ⊗[W] V) ≃ₛₗ[σ.toRingHom] (L ⊗[W] V)) (P : (L ⊗[W] V) →ₗ[L] (L ⊗[W] V)) (c : Module.Basis I W V)
    (hc : ∀ i, G^[r] (c.baseChange L i) = P (c.baseChange L i))
local notation "E" => fixedDual G P r hJ
local notation "C" => fixedBasis G P r hJ (c.baseChange L) hc hfix
local notation "N" => fixedLattice G P r hJ (c.baseChange L) hc hfix O

include hint in
omit [IsDomain W] in
theorem mem_fixedLattice_iff_extend (x : E) :
    x ∈ N ↔ ∃ l : Module.Dual W V, Module.Dual.baseChange L l = x.val := by
  rw [mem_fixedLattice G P r hJ _ hc hfix hint, dual_integral_iff c]

variable (H : Module.Dual L (L ⊗[W] V) →ₗ[L] (L ⊗[W] V)) (d : Wˣ)
  (A : FixedForm G P r hJ H (Units.map (algebraMap W L).toMonoidHom d))

include hint in
omit [IsDomain W] [IsFractionRing W L] [IsDomain O] [IsFractionRing O J] [IsScalarTower O J L] [Algebra O L] in
theorem fixedForm_integral_iff (x y : E) :
    A.form x y ∈ Set.range (algebraMap O J) ↔ x.val (H y.val) ∈ (algebraMap W L).range := by
  rw [hint, A.eval]
  change _ ↔ algebraMap W L d.val * _ ∈ _
  refine ⟨fun h => Subring.mul_mem _ ⟨_,rfl⟩ h, fun h => ?_⟩
  have he := Subring.mul_mem (algebraMap W L).range
    (show algebraMap W L (d⁻¹).val ∈ _ from ⟨_,rfl⟩) h
  rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at he

include hint in
theorem fixedLattice_selfDual
    (hH : ∀ φ : Module.Dual L T,
      (∃ l : Module.Dual W V, Module.Dual.baseChange L l = φ) ↔
      ∀ m : Module.Dual W V, φ (H (Module.Dual.baseChange L m)) ∈ (algebraMap W L).range)
    (x : E) : x ∈ N ↔ ∀ y ∈ N, A.form x y ∈ Set.range (algebraMap O J) := by
  have hm := mem_fixedLattice_iff_extend r hJ hfix hint G P c hc
  rw [hm, hH]
  constructor
  · intro hx y hy
    rw [fixedForm_integral_iff r hJ hint G P H d A]
    obtain ⟨l,hl⟩ := (hm y).mp hy
    rw [← hl]
    exact hx l
  · intro hx m
    have ht : Module.Dual.baseChange L m ∈ Submodule.span W (Set.range (c.baseChange L).dualBasis) :=
      (dual_integral_span c _).mp ⟨_,rfl⟩
    generalize Module.Dual.baseChange L m = z at ht ⊢
    induction ht using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      have hi := hx ((C) i) (Submodule.subset_span (Set.mem_range_self i))
      rwa [fixedForm_integral_iff r hJ hint G P H d A, fixedBasis_val] at hi
    | zero => simp
    | add a b _ _ ha hb =>
      rw [map_add, map_add]
      exact Subring.add_mem _ ha hb
    | smul a y _ hy =>
      rw [← algebraMap_smul L, map_smul, map_smul, smul_eq_mul]
      exact Subring.mul_mem _ ⟨_,rfl⟩ hy

end
end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
