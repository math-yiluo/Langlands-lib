import Langlands.Representation.RealReductive.CayleyAdjacentCharacters
import Langlands.Representation.RealReductive.FixedCartanInterior
import Langlands.Representation.RealReductive.FixedCartanFacet
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.FullSliceRegularCharacterConjugation

/-! # Density of rays from the rank-one wall -/
noncomputable section
set_option autoImplicit false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Filter
open scoped Classical ContDiff Manifold Topology TensorProduct
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
namespace RealCartanRootTriple
variable {h : LieSubalgebra ℝ R.lieAlgebra}
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1))
local notation "k" => P.inverseCayleyCartan (And.left hh)
variable {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}
  {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  (hg : R.compactCartanCorootGenerator β = P.inverseCayleyNormal hh.1)
variable {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
local notation "Δ₁" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "N" => P.inverseCayleyNormal (And.left hh)
local notation "T" => P.inverseCayleyTangent (And.left hh)
local notation "H" => (P.coroot : R.lieAlgebra)
variable (ha : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert β S : Finset _) : Set _))
  (hb : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert (-β) S : Finset _) : Set _))

open private compactDirection_lie from Langlands.Representation.RealReductive.RealCartanRootReflection
open private tmul_one_positive_mem_rootSpace tmul_one_ne_zero from
  Langlands.Representation.RealReductive.RealCartanRankOneFixed

include hα ht in
theorem realCartanRoot_eq_or_neg_of_compact_inverse {γ : h →ₗ[ℝ] ℂ} (hγ : R.IsRealCartanRoot h γ) :
    γ = α ∨ γ = -α := by
  apply R.hasReducedCartanRoots hh (r := (γ P.coroot).re / 2) hα.1 hγ.1
  ext X
  obtain ⟨⟨z,t⟩, rfl⟩ := P.splitWallChart.surjective X
  have hz : (α z.val).re = 0 := z.property
  have he : (γ z.val).re = 0 := cartanRoot_re_eq_zero_of_mem_realKAlgebra hh hγ.1 _
    (ht.2 (T z).property)
  apply Complex.ext
  · rw [LinearMap.smul_apply, Complex.smul_re, P.splitWallChart_apply, map_add, map_add,
      map_smul, map_smul, Complex.add_re, Complex.add_re, he, hz, Complex.smul_re,
      Complex.smul_re, P.coroot_value]
    simp only [smul_eq_mul]
    ring
  · rw [LinearMap.smul_apply, Complex.smul_im, hα.2, hγ.2, smul_zero]

include ha hb hg hα ht in
set_option maxHeartbeats 1400000 in
theorem isFixedRealRoot_of_compact_inverse [ConnectedSpace G] {b : R.cartanSubgroup h}
    (hk : (b : G) ∈ R.maximalCompact) : R.IsFixedRealRoot b α := by
  have hr := IsPositiveSystem.isRoot R _ ha (show β ∈ Δ₁ from Finset.mem_insert_self _ _)
  have hβ := P.eq_inverseCayleyRoot_of_generator hh ht hr hg
  have hn : ¬R.IsCompactRoot k β := hβ.symm ▸ P.not_isCompactRoot_inverseCayleyRoot hh
  obtain ⟨X,hX,hreg⟩ := exists_compactRegular_of_adjacent ht ha hb hn
  have hfix : R.adjoint (b : G) X = X := by
    obtain ⟨z,_,r,he⟩ := (P.mem_inverseCayleyCartan hh.1 X).mp X.property
    rw [hβ, P.inverseCayleyRoot_apply hh.1 X z r he] at hX
    have hr₀ : r = 0 := by simpa using hX
    rw [he, hr₀, zero_smul, add_zero, R.mem_cartanSubgroup.mp b.property _ z.property]
  obtain ⟨x,hx⟩ := R.exists_cartan_exp_eq_of_compactRegular ht ha hreg («k» := (b : G)) hk hfix
  have hd : R.adjoint (b : G) P.compactDirection = P.compactDirection := by
    rw [← hx]
    exact (R.mem_compactCartanSubgroup.mp ((compactCartanCharacterData R k ht).1 x)).2 _ (N).property
  have hc : R.adjoint (b : G) H = H := R.mem_cartanSubgroup.mp b.property _ P.coroot.property
  have he := R.adjoint_lie (b : G) P.compactDirection H
  rw [hd, hc, compactDirection_lie P, P.coroot_value, map_smul] at he
  have hs := (smul_right_injective _ (show -(2 : ℝ) ≠ 0 by norm_num)) he
  have hp : R.adjoint (b : G) P.positive = P.positive := by
    apply smul_right_injective _ (show (2 : ℝ) ≠ 0 by norm_num)
    rw [compactDirection, map_sub] at hd
    rw [map_add] at hs
    simp only [two_smul]
    calc
      _ = (R.adjoint (b : G) P.positive + R.adjoint (b : G) (R.daggerLie P.positive)) +
          (R.adjoint (b : G) P.positive - R.adjoint (b : G) (R.daggerLie P.positive)) := by abel
      _ = _ := by rw [hd, hs]; abel
  refine ⟨hα, Units.ext ?_⟩
  apply cartanRootCharacter_eq_one_of_fixed (R.finrank_cartanRootSpace_eq_one hh hα.1) b
    (tmul_one_positive_mem_rootSpace P hα) (tmul_one_ne_zero P.isSl2Triple.e_ne_zero)
  rw [R.complexAdjoint_tmul, hp]

include ha hb hg hα ht in
theorem exists_rankOneWall_near [ConnectedSpace G] {b : R.cartanSubgroup h}
    (hk : (b : G) ∈ R.maximalCompact) {U : Set h} (hU : U ∈ 𝓝 0) :
    ∃ Y ∈ U, ∃ l : R.cartanSubgroup h, (l : G) = (b : G) * R.cartanSlice h Y ∧
      IsRankOneCartanWall α l := by
  have hf := P.isFixedRealRoot_of_compact_inverse hh hα ht hg ha hb hk
  obtain ⟨Y,hy,l,hl⟩ := exists_genericCartanShift (R.zeroGroup_eq_top_of_isCompactCartan ht) hh hk hU
  refine ⟨Y,hy,l,hl.eq,fun γ hγ => (hl.roots γ hγ).trans ?_⟩
  exact ⟨fun e => P.realCartanRoot_eq_or_neg_of_compact_inverse hh hα ht e.1,
    fun e => e.elim (fun p => p.symm ▸ hf) (fun p => p.symm ▸ hf.neg hh)⟩

/-- Positive rays based at Cartan points where precisely the pair `±α` is fixed. -/
def positiveWallRays : Set G :=
  {x | ∃ l : R.cartanSubgroup h, IsRankOneCartanWall α l ∧
    ∃ t : ℝ, 0 < t ∧ x = (l : G) * R.exp (t • H)}

include ha hb hg hα ht in
theorem mem_closure_positiveWallRays [ConnectedSpace G] {b : R.cartanSubgroup h}
    (hk : (b : G) ∈ R.maximalCompact) {t : ℝ} (hp : 0 < t) :
    (b : G) * R.exp (t • H) ∈ closure P.positiveWallRays := by
  rw [mem_closure_iff]
  intro U hopen hu
  let f := fun Y : h => (b : G) * R.cartanSlice h Y * R.exp (t • H)
  have hc : Continuous f :=
    (continuous_const.mul (R.continuous_exp.comp continuous_subtype_val)).mul continuous_const
  have hU : f ⁻¹' U ∈ 𝓝 0 := (hopen.preimage hc).mem_nhds (by simpa [f] using hu)
  obtain ⟨Y,hy,l,he,hl⟩ := P.exists_rankOneWall_near hh hα ht hg ha hb hk hU
  exact ⟨f Y,hy,l,hl,t,hp,by rw [he]⟩

include ht in
theorem exists_eq_smul_coroot_of_split (X : R.cartanSplitSubspace h) :
    ∃ t : ℝ, (X : R.lieAlgebra) = t • H := by
  obtain ⟨⟨z,t⟩,he⟩ := P.splitWallChart.surjective (⟨X,X.property.1⟩ : h)
  have he' : (z.val : R.lieAlgebra) + t • H = X := congrArg Subtype.val he
  have hp : H ∈ R.pSpace := R.mem_pSpace.mpr (congrArg Subtype.val P.daggerLie_coroot)
  have hz : (z.val : R.lieAlgebra) ∈ R.pSpace := by
    rw [eq_sub_of_add_eq he']
    exact R.pSpace.sub_mem X.property.2.1 (R.pSpace.smul_mem t hp)
  have hzero : (z.val : R.lieAlgebra) = 0 :=
    Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint _ (ht.2 (T z).property) hz
  exact ⟨t,by simpa [hzero] using he'.symm⟩

open private positive_fixed from Langlands.Representation.RealReductive.InverseCayleyFacet
open private adjoint_reflectionRepresentative_coroot from
  Langlands.Representation.RealReductive.RealCartanRootReflection

include ha hb hg hα ht in
set_option maxHeartbeats 1200000 in
theorem exists_conj_mem_closure_positiveWallRays [ConnectedSpace G]
    (hR : R.IsConnectedRealPoints) (y : R.cartanSubgroup h) (hy : R.IsRegular (y : G)) :
    ∃ a : G, a * (y : G) * a⁻¹ ∈ closure P.positiveWallRays := by
  obtain ⟨e,he⟩ := R.exists_cartanSubgroupPolar hh
  obtain ⟨⟨c,X⟩,rfl⟩ := e.surjective y
  let b : R.cartanSubgroup h := ⟨c.val,c.property.1⟩
  have hk : (b : G) ∈ R.maximalCompact := c.property.2
  obtain ⟨t,ht'⟩ := P.exists_eq_smul_coroot_of_split hh ht X
  have hy' : (e (c,X) : G) = (b : G) * R.exp (t • H) := (he c X).trans (by rw [ht'])
  rw [hy'] at hy ⊢
  have hf := P.isFixedRealRoot_of_compact_inverse hh hα ht hg ha hb hk
  rcases lt_trichotomy t 0 with hn|heq|hp
  · have he₁ := P.reflectionRepresentative_conj_eq_of_adjoint_positive_eq hk
      (R.mem_fixedSubalgebra.mp (positive_fixed P hh hf))
    refine ⟨P.reflectionRepresentative,?_⟩
    rw [show ∀ a x y : G, a * (x * y) * a⁻¹ = (a * x * a⁻¹) * (a * y * a⁻¹) by
      intros; group, he₁, ← R.exp_adjoint_eq, map_smul,
      adjoint_reflectionRepresentative_coroot P, smul_neg, ← neg_smul]
    exact P.mem_closure_positiveWallRays hh hα ht hg ha hb hk (neg_pos.mpr hn)
  · subst t
    have hne := hf.ne_zero_of_regular hR hh (R.zeroGroup_eq_top_of_isCompactCartan ht)
      (0 : h) (by simpa using hy)
    exact False.elim (hne (by simp))
  · exact ⟨1, by simpa using P.mem_closure_positiveWallRays hh hα ht hg ha hb hk hp⟩

variable [MeasurableSpace G] [BorelSpace G] [ConnectedSpace G]

include ha hb hg hα ht in
set_option maxHeartbeats 1600000 in
/-- The ray comparison implies the character identity at every regular point
of the original Cartan, including points with negative coroot coordinate. -/
theorem eq_add_of_hasAdjacentWallValues (hR : R.IsConnectedRealPoints)
    {π : HilbertRepresentation.{v,i} G} {π₁ π₂ : HilbertRepresentation.{v,w} G}
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ Θ₁ Θ₂ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := R) π 1 μ Θ)
    (hΘ₁ : IsRegularCharacterFunction (R := R) π₁ 1 μ Θ₁)
    (hΘ₂ : IsRegularCharacterFunction (R := R) π₂ 1 μ Θ₂)
    (hv : P.HasAdjacentWallValues hh ht Θ Θ₁ Θ₂)
    (y : R.cartanSubgroup h) (hy : R.IsRegular (y : G)) :
    Θ y = Θ₁ y + Θ₂ y := by
  let h₀ := R.zeroGroup_eq_top_of_isCompactCartan ht
  let hs := R.lieSplitComponent_eq_bot_of_isCompactCartan ht
  let e := (R.fullSliceEquiv h₀).symm
  obtain ⟨a,ha'⟩ := P.exists_conj_mem_closure_positiveWallRays hh hα ht hg ha hb hR y hy
  have hr : ∀ g, R.IsRegular g → R.IsRegular (a * g * a⁻¹) :=
    fun g => (R.isRegular_conjugate_iff a g).mpr
  let x := a * (y : G) * a⁻¹
  have hc : ∀ f : R.zeroGroup → ℂ, ContinuousOn f {g : R.zeroGroup | R.IsRegular (g : G)} →
      ContinuousAt (f ∘ e) x := by
    intro f hf
    have hfc : ContinuousOn (f ∘ e) R.regularSet :=
      hf.comp e.continuous.continuousOn (fun _ h => h)
    exact hfc.continuousAt (R.isOpen_regularSet.mem_nhds (hr _ hy))
  have heq : Θ (e x) = Θ₁ (e x) + Θ₂ (e x) := by
    have : NeBot (𝓝[P.positiveWallRays] x) := mem_closure_iff_nhdsWithin_neBot.mp ha'
    refine tendsto_nhds_unique_of_eventuallyEq
      ((hc _ hΘ.1).continuousWithinAt (s := P.positiveWallRays))
      (((hc _ hΘ₁.1).add (hc _ hΘ₂.1)).continuousWithinAt (s := P.positiveWallRays)) ?_
    filter_upwards [self_mem_nhdsWithin] with g hmem
    obtain ⟨l,hl,t,hp,rfl⟩ := hmem
    have hv' := (hv.2 l hl).self_of_nhds t hp
    simp only [splitWallChart_apply, Submodule.coe_zero, zero_add] at hv'
    exact hv'
  change Θ (e (y : G)) = Θ₁ (e (y : G)) + Θ₂ (e (y : G))
  rw [← R.fullSliceCharacter_conj h₀ hs hΘ a hr hy,
    ← R.fullSliceCharacter_conj h₀ hs hΘ₁ a hr hy,
    ← R.fullSliceCharacter_conj h₀ hs hΘ₂ a hr hy]
  exact heq

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
