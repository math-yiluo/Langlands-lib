import Langlands.Representation.RealReductive.CompactCartanInfinitesimalCharacter
import Langlands.Representation.RealReductive.CompactCartanLowestWedge
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Dedup

/-! # The weights of the exterior power containing the lowest root wedge -/

noncomputable section

open LieModule Langlands.Algebra.HarishChandra Langlands.Archimedean
open scoped TensorProduct

set_option autoImplicit false

universe u v w

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

/-- The simultaneous eigenspace for the compact Cartan with real-linear weight `η`. -/
def compactCartanWeightSpace {V : Type w} [AddCommGroup V] [Module ℂ V]
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (η : 𝔱 →ₗ[ℝ] ℂ) : Submodule ℂ V :=
  ⨅ X : 𝔱, (d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))).eigenspace (η X)

theorem mem_compactCartanWeightSpace {V : Type w} [AddCommGroup V] [Module ℂ V]
    {d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} {η : 𝔱 →ₗ[ℝ] ℂ} {x : V} :
    x ∈ R.compactCartanWeightSpace d η ↔
      ∀ X : 𝔱, d ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) x = η X • x := by
  simp only [compactCartanWeightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

private theorem sum_toList_map {ι B : Type*} [AddCommMonoid B] (s : Finset ι) (f : ι → B) :
    (s.toList.map f).sum = ∑ i ∈ s, f i := by
  change ((s.toList.map f : List B) : Multiset B).sum = _
  rw [← Multiset.map_coe, Finset.coe_toList]
  rfl

/-- The exterior power at degree equal to the number of positive roots has a
weight basis whose weights lie above `-2ρ` by positive-root sums. Its weight
`-2ρ` labels exactly one basis vector. -/
theorem exists_exteriorAdjointWeightBasis (h𝔱 : R.IsCompactCartan 𝔱)
    (hΔ : R.IsPositiveSystem 𝔱 Δ) :
    let q := (R.positiveRootsFinset h𝔱 hΔ).card
    ∃ (ι : Type) (_ : Fintype ι) (b : Module.Basis ι ℂ (⋀[ℂ]^q R.complexLieAlgebra))
      (η : ι → 𝔱 →ₗ[ℝ] ℂ),
      (∀ j, b j ∈ R.compactCartanWeightSpace (R.exteriorAdjointLieHom q) (η j)) ∧
      (∀ j, ∃ roots : List (𝔱 →ₗ[ℝ] ℂ), (∀ α ∈ roots, α ∈ Δ) ∧
        η j = -(2 • rho Δ) + roots.sum) ∧ ∃! j, η j = -(2 • rho Δ) := by
  classical
  let P := R.positiveRootsFinset h𝔱 hΔ
  have ⟨X₀, hX₀, hΔX₀⟩ := hΔ
  obtain ⟨S, α, hw, hb, hcover⟩ := R.exists_sortedWeightBasis h𝔱 X₀ hX₀
  let value (i : Fin S.n) := (α i X₀).im
  let N := Finset.univ.filter fun i => value i < 0
  have hroot (i : Fin S.n) (hi : α i ≠ 0) : R.IsRoot 𝔱 (α i) := by
    refine ⟨hi, fun h => S.b.ne_zero i ?_⟩
    have hmem : S.b i ∈ R.rootSpace 𝔱 (α i) := hb i
    simpa [h] using hmem
  have hzero (i : Fin S.n) (hi : value i = 0) : α i = 0 := by
    by_contra hn
    exact hX₀ _ (hroot i hn)
      (Complex.ext ((compactCartanRootNegation R 𝔱 h𝔱 _ (hroot i hn)).1 X₀) hi)
  have hneg (i : Fin S.n) (hi : value i < 0) : -(α i) ∈ Δ := by
    have hn : α i ≠ 0 := fun h => hi.ne (by simp [value, h])
    rw [hΔX₀]
    exact ⟨(compactCartanRootNegation R 𝔱 h𝔱 _ (hroot i hn)).2,
      by simpa [value] using hi⟩
  have hpos (i : Fin S.n) (hi : 0 < value i) : α i ∈ Δ := by
    have hn : α i ≠ 0 := fun h => hi.ne' (by simp [value, h])
    rw [hΔX₀]
    exact ⟨hroot i hn, hi⟩
  let f (i : N) : P := ⟨-α i, (R.mem_positiveRootsFinset h𝔱 hΔ).mpr
    (hneg i (Finset.mem_filter.mp i.property).2)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro i j hij
      apply Subtype.ext
      have he : α i = α j := neg_injective (congrArg Subtype.val hij)
      apply S.line i j
      · intro hz
        have h := congrFun hz (R.complexCartanOne X₀)
        rw [hw i, R.complexCartanForm_one] at h
        have hi : value i < 0 := (Finset.mem_filter.mp i.property).2
        exact hi.ne (by simpa [value] using congrArg Complex.im h)
      · rw [hw i, hw j, he]
    · intro β
      have hβ := (R.mem_positiveRootsFinset h𝔱 hΔ).mp β.property
      obtain ⟨i, hi⟩ := hcover (-β.val)
        (compactCartanRootNegation R 𝔱 h𝔱 _ (hΔ.isRoot R 𝔱 hβ)).2
      have hp := (hΔX₀ ▸ hβ).2
      refine ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, ?_⟩
      · simpa [value, hi] using hp
      · exact Subtype.ext (by simp [f, hi])
  let e := Equiv.ofBijective f hf
  have hcard : N.card = P.card := by simpa using Fintype.card_congr e
  have hN : ∑ i ∈ N, α i = -(2 • rho Δ) := by
    calc
      _ = ∑ i : N, α i := (Finset.sum_coe_sort N _).symm
      _ = ∑ β : P, -β.val := Fintype.sum_equiv e _ _ fun i => by change α i = -(-α i); simp
      _ = _ := by
        rw [Finset.sum_neg_distrib]
        exact congrArg Neg.neg ((Finset.sum_coe_sort P id).trans
          (R.sum_positiveRootsFinset_eq_two_rho h𝔱 hΔ))
  let q := P.card
  let ι := Set.powersetCard (Fin S.n) q
  let η (s : ι) := ∑ i ∈ s.val, α i
  let roots (s : ι) :=
    ((N \ s.val).toList.map fun i => -α i) ++
      ((s.val.filter fun i => 0 < value i).toList.map α)
  have hmem (s : ι) : ∀ β ∈ roots s, β ∈ Δ := by
    intro β hβ
    rcases List.mem_append.mp hβ with h | h
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      exact hneg i (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_toList.mp hi)).1).2
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
      exact hpos i (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
  have hsum (s : ι) : η s = -(2 • rho Δ) + (roots s).sum := by
    have hsplit : η s = (∑ i ∈ N ∩ s.val, α i) + ∑ i ∈ s.val.filter (fun i => 0 < value i), α i := by
      have heq : s.val.filter (fun i => value i < 0) = N ∩ s.val := by
        ext i
        simp [N, and_comm]
      unfold η
      rw [← Finset.sum_filter_add_sum_filter_not s.val (fun i => value i < 0) α, heq]
      congr 1
      symm
      apply Finset.sum_subset
      · intro i hi
        obtain ⟨his, hp⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_filter.mpr ⟨his, not_lt_of_ge hp.le⟩
      · intro i hi hni
        obtain ⟨his, hn⟩ := Finset.mem_filter.mp hi
        have hp : ¬ 0 < value i := fun h => hni (Finset.mem_filter.mpr ⟨his, h⟩)
        exact hzero i (le_antisymm (le_of_not_gt hp) (le_of_not_gt hn))
    have hpart : (∑ i ∈ N \ s.val, α i) + ∑ i ∈ N ∩ s.val, α i = ∑ i ∈ N, α i := by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun i hi hj =>
        (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mp hj).2)]
      congr 1
      ext i
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    rw [hsplit, ← hN]
    simp only [roots, List.sum_append, sum_toList_map, Finset.sum_neg_distrib]
    rw [← hpart]
    abel
  refine ⟨ι, inferInstance, S.b.exteriorPower q, η, ?_, fun s => ⟨roots s, hmem s, hsum s⟩, ?_⟩
  · intro s
    rw [R.mem_compactCartanWeightSpace]
    intro X
    let a : Fin q ≃ s.val := (Set.powersetCard.orderIsoOfFin s).toEquiv
    let x (i : Fin q) := S.b (a i)
    have hx (i : Fin q) : LieAlgebra.ad ℂ R.complexLieAlgebra
        ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra)) (x i) = α (a i) X • x i :=
      (R.mem_cartanRootSpace 𝔱).mp (hb (a i)) X
    have hη : ∑ i, α (a i) X = η s X := by
      calc
        _ = ∑ i : s.val, α i X := Fintype.sum_equiv a _ _ fun _ => rfl
        _ = ∑ i ∈ s.val, α i X := Finset.sum_coe_sort s.val (fun i => α i X)
        _ = _ := (LinearMap.sum_apply s.val α X).symm
    rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
    change exteriorPowerDerivation q (LieAlgebra.ad ℂ R.complexLieAlgebra
      ((1 : ℂ) ⊗ₜ[ℝ] (X : R.lieAlgebra))) (exteriorPower.ιMulti ℂ q x) =
        η s X • exteriorPower.ιMulti ℂ q x
    rw [exteriorPowerDerivation_apply_ιMulti]
    simp only [hx, AlternatingMap.map_update_smul, Function.update_eq_self, ← Finset.sum_smul, hη]
  · refine ⟨⟨N, hcard⟩, hN, ?_⟩
    intro s hs
    have hzeroSum : (roots s).sum = 0 := by
      exact add_left_cancel ((hsum s).symm.trans (hs.trans (add_zero _).symm))
    have hnil : roots s = [] := by
      by_contra hne
      let evalIm : (𝔱 →ₗ[ℝ] ℂ) →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X₀
      have hlt : 0 < evalIm (roots s).sum := by
        rw [map_list_sum]
        refine List.sum_pos _ ?_ (by simpa using hne)
        intro x hx
        obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hx
        exact (hΔX₀ ▸ hmem s β hβ).2
      simp [hzeroSum] at hlt
    have hsub : N ⊆ s.val := by
      intro i hi
      by_contra hni
      have hm : -(α i) ∈ roots s := List.mem_append.mpr (Or.inl
        (List.mem_map.mpr ⟨i, Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hi, hni⟩), rfl⟩))
      simp [hnil] at hm
    apply Subtype.ext
    exact (Finset.eq_of_subset_of_card_le hsub (s.prop.trans hcard.symm).le).symm

end Langlands.RealReductive.RealReductiveGroup
