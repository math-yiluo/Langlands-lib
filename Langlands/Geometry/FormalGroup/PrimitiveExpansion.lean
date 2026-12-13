import Langlands.Geometry.FormalGroup.CovectorExpansion
import Langlands.Geometry.FormalGroup.CovectorTeichTensor
import Langlands.Geometry.FormalGroup.DieudonneCovectorPrimitives
import Langlands.Algebra.FiniteBialgebraHom

noncomputable section
open Filter Module TensorProduct
namespace Langlands.DieudonneCovectors
open WittCovector WittCovector.Expansion FiniteBialgebraHom

universe u
variable (p : ℕ) [Fact p.Prime] (k K : Type u)
    [Field k] [CharP k p] [PerfectRing k p] [Field K] [CharP K p] [PerfectRing K p] [Algebra k K]
    (A : Type u) [CommRing A] [Bialgebra k A] [CharP A p]
local notation "W" => WittVector p
local notation "P" => (primitives p k A)
local notation "AK" => K ⊗[k] A
local notation "inc" => (Algebra.TensorProduct.includeRight : A →ₐ[k] AK)
local instance scalar : Algebra (W k) (W K) := (WittVector.map (algebraMap k K)).toAlgebra
local instance charAK : CharP AK p := bialgebraCharP p K _
local instance charAA : CharP (A ⊗[k] A) p := bialgebraCharP p k _
local instance charAAK : CharP (K ⊗[k] (A ⊗[k] A)) p := bialgebraCharP p K _

variable (L : WittVector p K ⊗[WittVector p k] ↥(primitives p k A) →ₗ[WittVector p K] Full p (K ⊗[k] A))
    (hL : ∀ x : primitives p k A, L (1 ⊗ₜ[WittVector p k] x) = Full.map (Algebra.TensorProduct.includeRight : A →ₐ[k] K ⊗[k] A) x.val)
include hL

private theorem expansion_basis_term {ι : Type*} (b : Basis ι k K) (i : ι) (x : P) :
    L (WittVector.teichmuller p (b i) ⊗ₜ[W k] x) = term b i x.val := by
  have h := L.map_smul (WittVector.teichmuller p (b i)) (1 ⊗ₜ[W k] x)
  rwa [smul_tmul', smul_eq_mul, mul_one, hL] at h

/-- The coefficient comparison on the tensor product of primitives has trivial kernel. -/
theorem primitiveExpansion_injective (n : ℕ) (hn : ∀ x : P, p ^ n • x = 0) :
    Function.Injective L := by
  classical
  let : Nontrivial AK := (Bialgebra.counitAlgHom K AK).toRingHom.domain_nontrivial
  let b := Module.Free.chooseBasis k K
  refine (injective_iff_map_eq_zero L).mpr fun z hz => ?_
  obtain ⟨x,rfl⟩ := teichTensor_surjective b p n hn z
  rw [teichTensor_apply, map_sum] at hz
  simp only [expansion_basis_term p k K A L hL b] at hz
  have h := represents_finset b (fun i => (x i).val) x.support
  rw [hz] at h
  rw [teichTensor_apply]
  refine Finset.sum_eq_zero fun i hi => ?_
  have he := h.zero i
  simp only [hi, ↓reduceIte] at he
  rw [show x i = 0 from Subtype.ext he, tmul_zero]

/-- A full covector satisfying the extended primitive equation comes from a finite tensor
when the zeroth coefficient detects zero on primitives. -/
theorem primitiveExpansion_preimage [Module.Finite k A]
    (hzero : ∀ x : P, x.val.coeff 0 = 0 → x = 0) (y : Full p AK)
    (hy : Full.map (Algebra.TensorProduct.map (AlgHom.id k K) (Bialgebra.comulAlgHom k A)) y =
      Full.map (inclFirst k) y + Full.map (inclSecond k) y) : ∃ z, L z = y := by
  classical
  let : Nontrivial AK := (Bialgebra.counitAlgHom K AK).toRingHom.domain_nontrivial
  let : Nontrivial (K ⊗[k] (A ⊗[k] A)) :=
    (Bialgebra.counitAlgHom K (K ⊗[k] (A ⊗[k] A))).toRingHom.domain_nontrivial
  let := IsNoetherianRing.of_finite k A
  let b := Module.Free.chooseBasis k K
  obtain ⟨x,hx⟩ := exists_represents b y
  have hpr (i) : x i ∈ primitives p k A := by
    have hl := hx.map (Algebra.TensorProduct.includeLeft : A →ₐ[k] A ⊗[k] A)
    have hr := hx.map (Algebra.TensorProduct.includeRight : A →ₐ[k] A ⊗[k] A)
    have hd := (hx.map (Bialgebra.comulAlgHom k A)).add (hl.add hr).neg
    rw [hy, add_neg_cancel] at hd
    exact (mem_primitives_iff p k A).mpr (eq_of_sub_eq_zero (by
      rw [sub_eq_add_neg]
      exact hd.zero i))
  let a : _ → P := fun i => ⟨x i, hpr i⟩
  have hf : ∀ᶠ i in cofinite, x i = 0 := by
    filter_upwards [hx.sparse.finite 0] with i hi
    exact congrArg Subtype.val (hzero (a i) hi)
  let s := (eventually_cofinite.mp hf).toFinset
  have hs : ∀ i ∉ s, x i = 0 := fun i hi => by
    by_contra hn
    apply hi
    rw [Set.Finite.mem_toFinset]
    exact hn
  refine ⟨∑ i ∈ s, WittVector.teichmuller p (b i) ⊗ₜ[W k] a i, ?_⟩
  rw [map_sum]
  simp only [expansion_basis_term p k K A L hL b]
  exact hx.sum_eq s hs

end Langlands.DieudonneCovectors
