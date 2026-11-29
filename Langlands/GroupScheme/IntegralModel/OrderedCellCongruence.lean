import Langlands.AlgebraicGeometry.CongruenceChart
import Langlands.GroupScheme.IntegralModel.CongruenceCell
import Langlands.GroupScheme.IntegralModel.SpecialFibreKernelOrderedCell

/-! # Congruence kernels through an ordered open cell

Let `M` be an integral model of `G` over a local domain and let the ordered multiplication of
finitely many factor models `N i → M` be an open immersion. Every integral point of `M` that
is congruent to the identity modulo the `k`-th power of the maximal ideal is the ordered
product of integral points of the factors that are congruent to the identity at the same
level. With the converse inclusion, which holds for any homomorphisms of models, the
`k`-th congruence subgroup of `M` is the ordered product of those of the factors.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

open RelativeRoot Langlands.AlgebraicGeometry.CongruenceChart

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field K] [Algebra R K] [IsFractionRing R K]
    {G : GroupScheme (Spec (CommRingCat.of K))} {M : IntegralModel R K G}
    {n : ℕ} {A : Fin n → GroupScheme (Spec (CommRingCat.of K))} {incl : ∀ i, A i ⟶ G}
    {N : ∀ i, IntegralModel R K (A i)}

omit [IsLocalRing R] in
/-- The ordered product of identity sections is the identity section. -/
theorem one_comp_orderedMultiplication (φ : ∀ i, (N i).Hom M (incl i)) :
    (1 : rationalPoints (∏ᶜ fun i => (N i).group)) ≫
        orderedMultiplication (fun i => (φ i).hom) = (1 : M.integralSections) := by
  rw [comp_orderedMultiplication, map_one]
  unfold orderedPoints
  have h1 : ∀ i, ((1 : ∀ i, Over.mk (𝟙 (Spec (CommRingCat.of R))) ⟶ (N i).group.X) i ≫
      (φ i).hom.hom.hom) = (1 : M.integralSections) := fun i =>
    map_one (rationalPoints.map (φ i).hom)
  simp only [h1, List.ofFn_const, List.prod_replicate, one_pow]

/-- **Congruence factors through an ordered open cell.** If the ordered multiplication of
the factor homomorphisms `φ i : N i → M` is an open immersion, every element of the `k`-th
congruence subgroup of `M` is the ordered product of the generic points of integral points
of the `N i` lying in their `k`-th congruence kernels. -/
theorem exists_congruenceFactors_of_isOpenImmersion (φ : ∀ i, (N i).Hom M (incl i))
    (hcell : IsOpenImmersion (orderedMultiplication fun i => (φ i).hom).left)
    (k : ℕ+) {g : rationalPoints G} (hg : g ∈ M.congruenceSubgroupAt k) :
    ∃ z : ∀ i, (N i).integralSections, (∀ i, z i ∈ (N i).congruenceKernelAt k) ∧
      g = (List.ofFn fun i =>
        rationalPoints.map (incl i) ((N i).integralPointMap (z i))).prod := by
  obtain ⟨x, hx, rfl⟩ := hg
  let c := orderedMultiplication fun i => (φ i).hom
  let s : rationalPoints (∏ᶜ fun i => (N i).group) := 1
  have hs : s ≫ c = (1 : M.integralSections) := one_comp_orderedMultiplication φ
  have hxk : x ∈ M.congruenceKernelAt k := hx
  obtain ⟨⟨y, hy⟩, hyx⟩ := (sectionFiberMap_bijective c s k).2
    (congruenceKernelSectionFiberEquiv M k (s ≫ c) hs ⟨x, hxk⟩)
  have hyc : y ≫ c = x := congrArg Subtype.val hyx
  refine ⟨finiteProductPointsEquiv _ _ y, fun i => ?_, ?_⟩
  · have hone : (1 : rationalPoints (∏ᶜ fun i => (N i).group)) ≫ (Pi.π (fun i => (N i).group) i).hom.hom =
        (1 : (N i).integralSections) :=
      congrFun (map_one (finiteProductPointsEquiv (fun i => (N i).group)
        (Over.mk (𝟙 (Spec (CommRingCat.of R)))))) i
    have hyi : congruenceTestMap R k ≫ (y ≫ (Pi.π (fun i => (N i).group) i).hom.hom) =
        congruenceTestMap R k ≫ (1 : (N i).integralSections) := by
      rw [← Category.assoc, hy, Category.assoc, hone]
    exact ((congruenceKernelSectionFiberEquiv (N i) k 1 rfl).symm ⟨_, hyi⟩).property
  · rw [← hyc, comp_orderedMultiplication, integralPointMap_orderedPoints]

/-- Conversely, any ordered product of factor points in the `k`-th congruence kernels lies in
the `k`-th congruence subgroup of `M`. -/
theorem orderedProduct_mem_congruenceSubgroupAt (φ : ∀ i, (N i).Hom M (incl i)) (k : ℕ+)
    (z : ∀ i, (N i).integralSections) (hz : ∀ i, z i ∈ (N i).congruenceKernelAt k) :
    (List.ofFn fun i =>
        rationalPoints.map (incl i) ((N i).integralPointMap (z i))).prod ∈
      M.congruenceSubgroupAt k := by
  refine (M.congruenceSubgroupAt k).list_prod_mem fun g hg => ?_
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hg
  exact (φ i).map_mem_congruenceSubgroupAt k ⟨z i, hz i, rfl⟩

end Langlands.GroupScheme.IntegralModel
