import Langlands.Representation.RealReductive.CompactNumeratorDenominator
import Langlands.Representation.RealReductive.CompactKTypeCartanWeight
import Langlands.Algebra.HarishChandra.RootKernelEigenvector

/-! # The finite Cartan character of a compact type -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup
open FormalCharacter AddMonoidAlgebra Langlands.Algebra.HarishChandra Langlands.Archimedean
open scoped TensorProduct
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
  (ht : R.IsCompactCartan 𝔱) {V : Type w} [AddCommGroup V] [Module ℂ V]
  {d : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  {σ : Representation ℂ R.maximalCompact V}

local notation "W" => (𝔱 →ₗ[ℝ] ℂ)
local notation "K" => R.kAlgebra
local notation "H" => R.complexCartanSubalgebra 𝔱
local notation "E" => R.compactCartanKWeightSpace ht d
open private complexCartanEquiv from Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter

/-- The joint weight spaces span an irreducible finite-dimensional module. -/
theorem exists_compactNumerator_basis [FiniteDimensional ℂ V] (hd : R.IsPositiveSystem 𝔱 Δ)
    (hi : IsIrreducibleLieRepresentation d) :
    ∃ (I : Type w) (_ : Fintype I) (b : Module.Basis I ℂ V) (wt : I → W),
      ∀ i, b i ∈ E (wt i) := by
  classical
  let := hi.1
  let e := R.complexCartanInKEquiv ht
  let a (Y : H) := d (e Y : K)
  have hc (X Y : H) : Commute (a X) (a Y) := by
    have : IsLieAbelian H := R.isLieAbelian_complexCartan ht.1
    apply sub_eq_zero.mp
    change ⁅d (e X : K), d (e Y : K)⁆ = 0
    rw [← LieHom.map_lie, ← LieSubalgebra.coe_bracket, ← LieEquiv.map_lie,
      trivial_lie_zero H H X Y, map_zero, ZeroMemClass.coe_zero, map_zero]
  obtain ⟨x, hx, hw⟩ := exists_common_eigenvector_of_finrank_eq _ V a hc rfl
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  let f : H →ₗ[ℂ] ℂ := ℓ ∘ₗ LinearMap.applyₗ x ∘ₗ d.toLinearMap ∘ₗ
    (R.complexCartanInK ht).incl.toLinearMap ∘ₗ e.toLinearMap
  let μ : W := ((f ∘ₗ (complexCartanEquiv R 𝔱).toLinearMap).restrictScalars ℝ) ∘ₗ
    TensorProduct.mk ℝ ℂ 𝔱 1
  have hμ : x ∈ E μ := by
    apply (R.mem_compactCartanKWeightSpace ht).mpr
    intro X
    obtain ⟨c, h⟩ := hw (R.complexCartanOne X)
    change a (R.complexCartanOne X) x = ℓ (a (R.complexCartanOne X) x) • x
    rw [h, map_smul, hℓ, smul_eq_mul, mul_one]
  obtain ⟨X₀, hreg, he⟩ := hd
  obtain ⟨B, β, _, hroot, _⟩ := R.exists_sortedWeightBasis_kAlgebra ht X₀ hreg he
  let U := ⨆ ν : W, E ν
  have hstable (i : Fin B.n) : U ≤ U.comap (d (B.b i)) := by
    refine iSup_le fun ν y hy => Submodule.mem_iSup_of_mem (ν + β i) ?_
    simpa only [one_smul, pow_one] using R.pow_mem_compactCartanKWeightSpace ht d (hroot i) hy 1
  have htop : U = ⊤ := by
    apply (hi.2 U ?_).resolve_left
    · exact (Submodule.ne_bot_iff _).mpr ⟨x, Submodule.mem_iSup_of_mem μ hμ, hx⟩
    intro Y y hy
    rw [← B.b.sum_repr Y, map_sum, LinearMap.sum_apply]
    refine U.sum_mem fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply]
    exact U.smul_mem _ (hstable i hy)
  let S : Set V := {y | ∃ ν : W, y ∈ E ν}
  have hS : Submodule.span ℂ S = ⊤ := by
    apply top_unique
    rw [← htop]
    exact iSup_le fun ν y hy => Submodule.subset_span (show y ∈ S from ⟨ν, hy⟩)
  obtain ⟨T, hT, hspanT, hli⟩ := exists_linearIndependent ℂ S
  let _ : Finite T := hli.finite
  let b := Module.Basis.mk hli (by rw [Subtype.range_coe, hspanT, hS])
  have hb (i : T) : ∃ ν : W, b i ∈ E ν := by
    change (b i : V) ∈ S
    simpa [b] using hT i.2
  choose wt hwt using hb
  exact ⟨T, Fintype.ofFinite T, b, wt, hwt⟩

variable {I : Type*} (b : Module.Basis I ℂ V) (wt : I → 𝔱 →ₗ[ℝ] ℂ)
  (hb : ∀ i, b i ∈ R.compactCartanKWeightSpace ht d (wt i))
include hb

theorem compactNumerator_coord {ν : W} {x : V} (hx : x ∈ E ν) {i : I} (hi : wt i ≠ ν) :
    b.coord i x = 0 := by
  classical
  by_contra hc
  apply hi
  ext X
  let Y : K := R.complexCartanInKEquiv ht (R.complexCartanOne X)
  have hcomp : (b.coord i).comp (d Y) = wt i X • b.coord i := by
    apply b.ext
    intro j
    change b.coord i (d Y (b j)) = wt i X * b.coord i (b j)
    rw [(R.mem_compactCartanKWeightSpace ht).mp (hb j) X, map_smul]
    by_cases hj : j = i
    · subst j
      rfl
    · simp [Module.Basis.coord_apply, hj]
  have he := LinearMap.congr_fun hcomp x
  change b.coord i (d Y x) = wt i X * b.coord i x at he
  rw [(R.mem_compactCartanKWeightSpace ht).mp hx X, map_smul, smul_eq_mul] at he
  exact mul_right_cancel₀ hc he.symm

variable [Fintype I]

theorem compactNumerator_coeff (ν : W) :
    (charSum wt).coeff ν = (Module.finrank ℂ (E ν) : ℂ) := by
  classical
  have hspan : E ν = Submodule.span ℂ (Set.range (b ∘ fun i : {i // wt i = ν} => (i : I))) := by
    apply le_antisymm
    · intro x hx
      rw [← b.sum_repr x]
      apply Submodule.sum_mem
      intro i _
      by_cases hi : wt i = ν
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      · rw [← Module.Basis.coord_apply, R.compactNumerator_coord ht b wt hb hx hi, zero_smul]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      change b i ∈ E ν
      simpa only [i.property] using hb i
  let B := Module.Basis.span (b.linearIndependent.comp
    (f := fun i : {i // wt i = ν} => (i : I)) Subtype.val_injective)
  rw [hspan, Module.finrank_eq_card_basis B, charSum, coeff_sum, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply, Fintype.card_subtype]

end Langlands.RealReductive.RealReductiveGroup
