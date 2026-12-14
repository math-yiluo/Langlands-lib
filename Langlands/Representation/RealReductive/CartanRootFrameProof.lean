import Langlands.Representation.RealReductive.CartanRootFrameStatement
import Langlands.Representation.RealReductive.CartanRootDecomposition
import Langlands.Representation.RealReductive.CartanRootSpaceDimension
import Langlands.Representation.RealReductive.CartanRootAction
import Mathlib.Algebra.Module.Submodule.Union

open Module Langlands.LinearAlgebra.WeightedBasis
open scoped TensorProduct
set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

private theorem separates_labels {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : Set V) (hs : s.Finite) : ∃ f : Dual ℝ V, Set.InjOn f s := by
  let := hs.fintype
  let I := {p : s × s // (p.1 : V) ≠ p.2}
  obtain ⟨f, hf⟩ := exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun p : I => (p.val.1 : V) - p.val.2) (fun p => sub_ne_zero.mpr p.property)
  refine ⟨f, fun x hx y hy he => ?_⟩
  by_contra hn
  exact hf ⟨(⟨x, hx⟩, ⟨y, hy⟩), hn⟩ (by change f (x - y) = 0; rw [map_sub, he, sub_self])

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {h : LieSubalgebra ℝ R.lieAlgebra}

private theorem root_basis_exists (hh : R.IsCartanSubalgebra h) :
    ∃ (b : Basis (Fin (finrank ℂ R.complexLieAlgebra)) ℂ R.complexLieAlgebra)
      (a : Fin (finrank ℂ R.complexLieAlgebra) → (h →ₗ[ℝ] ℂ)),
        ∀ i, b i ∈ R.cartanRootSpace h (a i) := by
  classical
  let s := {x : R.complexLieAlgebra | ∃ α, x ∈ R.cartanRootSpace h α}
  have hs : ⊤ ≤ Submodule.span ℂ s := by
    rw [← R.iSup_cartanRootSpace_eq_top hh]
    exact iSup_le fun α _ hx => Submodule.subset_span (show _ ∈ s from ⟨α, hx⟩)
  obtain ⟨t, hts, ht, hli⟩ := exists_linearIndependent ℂ s
  have ht' : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val : t → R.complexLieAlgebra)) := by
    rw [Subtype.range_coe, ht]
    exact hs
  let c := Basis.mk hli ht'
  let e := c.indexEquiv (finBasis ℂ R.complexLieAlgebra)
  have hm (i) : ∃ α, (c.reindex e) i ∈ R.cartanRootSpace h α := by
    rw [Basis.reindex_apply, show c = Basis.mk hli ht' from rfl, Basis.mk_apply]
    exact hts (e.symm i).property
  choose a ha using hm
  exact ⟨c.reindex e, a, ha⟩

variable {ι : Type*} [Fintype ι] (b : Basis ι ℂ R.complexLieAlgebra) (a : ι → (h →ₗ[ℝ] ℂ))
  (ha : ∀ i, b i ∈ R.cartanRootSpace h (a i))

include ha in
private theorem root_space_eq (α : h →ₗ[ℝ] ℂ) :
    R.cartanRootSpace h α = supp b (fun i => a i = α) := by
  classical
  apply le_antisymm
  · intro x hx i hi
    by_contra hn
    apply hi
    apply LinearMap.ext
    intro Y
    have e : (b.coord i).comp (R.cartanAdjointEndomorphism Y) = a i Y • b.coord i := by
      apply b.ext
      intro j
      change b.repr (⁅(1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra), b j⁆) i = a i Y * b.repr (b j) i
      rw [(R.mem_cartanRootSpace h).mp (ha j) Y, map_smul, Finsupp.smul_apply, smul_eq_mul,
        b.repr_self, Finsupp.single_apply]
      split <;> simp_all only [mul_zero, mul_one]
    have ex := LinearMap.congr_fun e x
    change b.repr (⁅(1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra), x⁆) i = a i Y * b.repr x i at ex
    rw [(R.mem_cartanRootSpace h).mp hx Y, map_smul, Finsupp.smul_apply, smul_eq_mul] at ex
    exact mul_right_cancel₀ hn ex.symm
  · intro x hx
    exact map_mem_of_basis b LinearMap.id (fun j hj => hj ▸ ha j) hx

private theorem unique_index (hh : R.IsThetaStableCartan h)
    (he : ∀ α, R.cartanRootSpace h α = supp b (fun i => a i = α))
    (α : h →ₗ[ℝ] ℂ) (hα : R.IsCartanRoot h α) : ∃! i, a i = α := by
  classical
  obtain ⟨x, hx, hn⟩ := (R.cartanRootSpace h α).ne_bot_iff.mp hα.2
  have hex : ∃ i, a i = α := by
    by_contra! hne
    rw [he] at hx
    exact hn (b.repr.injective (by ext i; rw [hx i (hne i), map_zero]; rfl))
  obtain ⟨i, hi⟩ := hex
  refine ⟨i, hi, fun j hj => ?_⟩
  let y : R.cartanRootSpace h α := ⟨b i, by rw [he]; exact basis_mem_supp b hi⟩
  have hy : y ≠ 0 := fun hy => b.ne_zero i (congrArg Subtype.val hy)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' y hy).mp
    (R.finrank_cartanRootSpace_eq_one hh hα) ⟨b j, by rw [he]; exact basis_mem_supp b hj⟩
  have hc' : c • b i = b j := congrArg Subtype.val hc
  by_contra hn'
  have e := congrArg (fun z => b.repr z j) hc'
  simp [Basis.repr_self, Ne.symm hn'] at e

/-- Root bases and compatible real gradings of a θ-stable Cartan. -/
theorem cartanRootFrame (R : RealReductiveGroup A G) : CartanRootFrameStatement R := by
  intro h hh
  obtain ⟨b, a, ha⟩ := root_basis_exists hh.1
  have he := root_space_eq b a ha
  refine ⟨⟨b, a, ha, he, unique_index b a hh he,
    separates_labels _ ((Set.finite_range a).insert 0), ?_, ?_, ?_, ?_⟩⟩
  · intro f i j
    have hm := R.lie_mem_cartanRootSpace_add (ha i) (ha j)
    rw [he] at hm
    exact supp_mono b (fun k hk => by simp only [Function.comp_apply, hk, map_add]) hm
  · intro f x hx
    have hd : ∀ Y ∈ h, R.daggerLie Y ∈ h := by
      intro Y hY
      have hm : R.lieCartan Y ∈ h.toSubmodule.map R.lieCartan := ⟨Y, hY, rfl⟩
      rw [hh.2] at hm
      exact h.toSubmodule.neg_mem_iff.mp hm
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : 0 < (-(f ∘ a)) i
    · rw [R.complexDagger_smul]
      apply Submodule.smul_mem
      have hm := (RealReductiveGroup.complexDagger_mem_neg_and_ne_zero hd (ha i) (b.ne_zero i)).1
      rw [he] at hm
      exact supp_mono b (fun j hj => by simp only [Function.comp_apply, hj, map_neg]; exact hi.le) hm
    · rw [hx i hi, zero_smul, map_zero]
      exact Submodule.zero_mem _
  · intro g i hi
    exact RealReductiveGroup.complexAdjoint_eq_self_of_mem_zeroRootSpace hh.1 g (hi ▸ ha i)
  · intro g i hi
    exact RealReductiveGroup.complexAdjoint_eq_cartanRootCharacter_smul hh
      ⟨hi, (R.cartanRootSpace h (a i)).ne_bot_iff.mpr ⟨b i, ha i, b.ne_zero i⟩⟩ g (ha i)

end Langlands.RealReductive
