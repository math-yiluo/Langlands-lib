import Langlands.Representation.RealReductive.FixedCartanFacet
import Langlands.Representation.RealReductive.RealCartanRankOneCoordinates

noncomputable section

open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup Langlands.Algebra.LieEnvelopingEquiv
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false
namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
local notation "S" => (𝔱.toSubmodule ⊓ R.pSpace)
open Filter _root_.Topology
variable {R} {α : 𝔱 →ₗ[ℝ] ℂ}

namespace RealCartanRootTriple
open private tmul_one_positive_mem_rootSpace tmul_one_negative_mem_rootSpace from
  Langlands.Representation.RealReductive.RealCartanRankOneFixed

variable (P : R.RealCartanRootTriple 𝔱 α) (ht : R.IsThetaStableCartan 𝔱)
local notation "C" => P.inverseCayleyCartan (And.left ht)

/-- Regard a split vector on the original wall as a split vector of the adjacent Cartan. -/
def inverseCayleySplitVector (Z : ↥S) (hz : R.cartanSplitRoot 𝔱 α Z = 0) :
    ↥((C).toSubmodule ⊓ R.pSpace) :=
  ⟨Z.val, (P.mem_inverseCayleyCartan ht.1 _).mpr ⟨R.splitCartanInclusion 𝔱 Z, hz, 0, by rw [zero_smul, add_zero]; rfl⟩,
    Z.property.2⟩

include ht in
private theorem positive_fixed {k : R.cartanSubgroup 𝔱} (ha : R.IsFixedRealRoot k α) :
    P.positive ∈ R.fixedSubalgebra (k : G) := by
  have h := complexAdjoint_eq_cartanRootCharacter_smul ht ha.1.1 k
    (tmul_one_positive_mem_rootSpace P ha.1)
  rw [ha.2, Units.val_one, one_smul, R.complexAdjoint_tmul] at h
  exact R.mem_fixedSubalgebra.mpr <| by
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) h

include P ht in
theorem mem_cartanSubgroup_inverseCayley {k : R.cartanSubgroup 𝔱}
    (ha : R.IsFixedRealRoot k α) : (k : R.zeroGroup) ∈ R.cartanSubgroup C := by
  have hn := ha.neg ht
  have h := complexAdjoint_eq_cartanRootCharacter_smul ht hn.1.1 k
    (tmul_one_negative_mem_rootSpace P ha.1)
  rw [hn.2, Units.val_one, one_smul, R.complexAdjoint_tmul] at h
  have he := R.mem_fixedSubalgebra.mp (P.positive_fixed ht ha)
  have hf : R.adjoint (k : G) (R.daggerLie P.positive) = R.daggerLie P.positive := by
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) h
  apply R.mem_cartanSubgroup.mpr
  intro X hx
  obtain ⟨Z, _, c, rfl⟩ := (P.mem_inverseCayleyCartan ht.1 X).mp hx
  rw [map_add, map_smul, (R.mem_cartanSubgroup.mp k.property) _ Z.property,
    compactDirection, map_sub, he, hf]

/-- The adjacent Cartan has no fixed real root at a rank-one wall point.
Its common Cartan kernel is central in the fixed algebra and the remaining
direction is compact. -/
theorem not_fixedRealRoot_inverseCayley (ha : R.IsRealCartanRoot 𝔱 α)
    {b : R.cartanSubgroup 𝔱} (hb : IsRankOneCartanWall α b)
    {b' : R.cartanSubgroup C} (he : (b' : G) = (b : G)) (β : C →ₗ[ℝ] ℂ) :
    ¬ R.IsFixedRealRoot b' β := by
  intro hβ
  have ht' := P.isThetaStableCartan_inverseCayleyCartan ht
  obtain ⟨Q⟩ := R.nonempty_realCartanRootTriple ht' hβ.1
  have hq := Q.positive_fixed ht' hβ
  rw [he] at hq
  obtain ⟨Z, hz, c, hc⟩ := (P.mem_inverseCayleyCartan ht.1 Q.coroot).mp Q.coroot.property
  let W : C := ⟨Z, (P.mem_inverseCayleyCartan ht.1 _).mpr ⟨Z, hz, 0, by simp⟩⟩
  let T : C := ⟨P.compactDirection, (P.mem_inverseCayleyCartan ht.1 _).mpr
    ⟨0, by simp, 1, by simp⟩⟩
  have hw : ⁅(W : R.lieAlgebra), Q.positive⁆ = 0 := congrArg Subtype.val
    (P.rankOneRootKernelInclusion_lie_eq_zero ht ha hb ⟨Z, hz⟩ ⟨Q.positive, hq⟩)
  rw [Q.positive_bracket] at hw
  have hw' := (smul_eq_zero.mp hw).resolve_right Q.isSl2Triple.e_ne_zero
  have ht0 := cartanRoot_re_eq_zero_of_mem_realKAlgebra ht' hβ.1.1 T
    (R.mem_realKAlgebra.mpr (congrArg Subtype.val P.daggerLie_compactDirection))
  have hv := Q.coroot_value
  rw [show Q.coroot = W + c • T from Subtype.ext hc, map_add, map_smul, Complex.add_re,
    Complex.smul_re, hw', ht0, smul_zero, zero_add] at hv
  exact (by norm_num : (0 : ℝ) ≠ 2) hv

end RealCartanRootTriple

theorem isFixedRealRoot_mul_slice_iff (ht : R.IsThetaStableCartan 𝔱)
    {x y : R.cartanSubgroup 𝔱} {Y : 𝔱} (he : (y : G) = (x : G) * R.cartanSlice 𝔱 Y)
    (ha : R.IsRealCartanRoot 𝔱 α) (hz : (α Y).re = 0) :
    R.IsFixedRealRoot y α ↔ R.IsFixedRealRoot x α := by
  have hy : ((x⁻¹ * y : R.cartanSubgroup 𝔱) : G) = R.exp Y := by
    change (x : G)⁻¹ * (y : G) = _
    rw [he, inv_mul_cancel_left]; rfl
  have h := cartanRootCharacter_eq_exp_of_coe_eq_exp ht ha.1 Y (x⁻¹ * y) hy
  rw [show α Y = 0 from Complex.ext hz (ha.2 _), Complex.exp_zero] at h
  have heq : R.cartanRootCharacter 𝔱 α (x⁻¹ * y) = 1 := Units.ext h
  rw [map_mul, map_inv, inv_mul_eq_one] at heq
  unfold IsFixedRealRoot
  rw [heq]

namespace RealCartanRootTriple
variable (P : R.RealCartanRootTriple 𝔱 α) (ht : R.IsThetaStableCartan 𝔱)
  {k l : R.cartanSubgroup 𝔱} {d Z : ↥(𝔱.toSubmodule ⊓ R.pSpace)}
  {t : Finset (𝔱 →ₗ[ℝ] ℂ)}
local notation "C" => P.inverseCayleyCartan (And.left ht)
local notation "J" => P.inverseCayleySplitVector ht

theorem inverseCayleySplitVector_ne_wall (h₀ : R.zeroGroup = ⊤)
    (hg : R.IsRegular ((k : G) * R.exp d.val))
    (hb : R.IsFixedWallBasis k d t) (hf : R.IsFixedCartanFacet t α Z)
    (hl : (l : G) ∈ R.maximalCompact)
    (hc : ∀ γ, R.IsCartanRoot 𝔱 γ → ((R.cartanRootCharacter 𝔱 γ l : ℂ) = 1 ↔ R.IsFixedRealRoot k γ))
    {m : R.cartanSubgroup C} {K : C} (hK : (K : R.lieAlgebra) ∈ R.realKAlgebra)
    (hm : (m : G) = (l : G) * R.cartanSlice C K)
    {β : C →ₗ[ℝ] ℂ} (hβ : R.IsFixedRealRoot m β) :
    R.cartanSplitRoot C β (J Z hf.zero) ≠ 0 := by
  have ha := (hb.positive α hf.mem).1
  have hal : R.IsFixedRealRoot l α := ⟨ha.1, Units.ext ((hc α ha.1.1).mpr ha)⟩
  let l' : R.cartanSubgroup C := ⟨l, P.mem_cartanSubgroup_inverseCayley ht hal⟩
  have ht' := P.isThetaStableCartan_inverseCayleyCartan ht
  have he : (m : G) = (l' : G) * R.cartanSlice C K := hm
  have hl' := (isFixedRealRoot_mul_slice_iff ht' he hβ.1
    (cartanRoot_re_eq_zero_of_mem_realKAlgebra ht' hβ.1.1 K hK)).mp hβ
  obtain ⟨b, heq, hwall⟩ := hf.exists_rankOneCartanWall hb h₀ ht hg hl hc
  have hab : R.IsFixedRealRoot b α := ⟨ha.1, Units.ext ((hwall α ha.1.1).mpr (Or.inl rfl))⟩
  let b' : R.cartanSubgroup C := ⟨b, P.mem_cartanSubgroup_inverseCayley ht hab⟩
  have he' : (b' : G) = (l' : G) * R.cartanSlice C (R.splitCartanInclusion C (J Z hf.zero)) := heq
  intro hz
  exact P.not_fixedRealRoot_inverseCayley ht ha.1 hwall (b' := b') rfl β
    ((isFixedRealRoot_mul_slice_iff ht' he' hβ.1 hz).mpr hl')

/-- Along a ray in the closed facet, every adjacent fixed real root
positive at the starting point has nonnegative slope. -/
theorem inverseCayleySplitVector_nonneg (h₀ : R.zeroGroup = ⊤)
    (hg : R.IsRegular ((k : G) * R.exp d.val))
    (hb : R.IsFixedWallBasis k d t) (hf : R.IsFixedCartanFacet t α Z)
    (hl : (l : G) ∈ R.maximalCompact)
    (hc : ∀ γ, R.IsCartanRoot 𝔱 γ → ((R.cartanRootCharacter 𝔱 γ l : ℂ) = 1 ↔ R.IsFixedRealRoot k γ))
    {m : R.cartanSubgroup C} {K : C} (hK : (K : R.lieAlgebra) ∈ R.realKAlgebra)
    (hm : (m : G) = (l : G) * R.cartanSlice C K)
    {Y : ↥S} (hy : ∀ γ ∈ t, 0 ≤ R.cartanSplitRoot 𝔱 γ Y) (hz : R.cartanSplitRoot 𝔱 α Y = 0)
    {β : C →ₗ[ℝ] ℂ} (hβ : R.IsFixedRealRoot m β)
    (hp : 0 < R.cartanSplitRoot C β (J Z hf.zero)) :
    0 ≤ R.cartanSplitRoot C β (J Y hz) := by
  let f := R.cartanSplitRoot C β
  by_contra! hn
  let s := -f (J Z hf.zero) / f (J Y hz)
  have hs : 0 < s := div_pos_of_neg_of_neg (neg_neg_of_pos hp) hn
  have hf' : R.IsFixedCartanFacet t α (Z + s • Y) := by
    refine ⟨hf.mem, ?_, fun γ hγ hne => ?_⟩
    · rw [map_add, map_smul, hf.zero, hz, smul_zero, zero_add]
    rw [map_add, map_smul, smul_eq_mul]
    exact add_pos_of_pos_of_nonneg (hf.strict γ hγ hne) (mul_nonneg hs.le (hy γ hγ))
  apply P.inverseCayleySplitVector_ne_wall ht h₀ hg hb hf' hl hc hK hm hβ
  change f (J Z hf.zero + s • J Y hz) = 0
  dsimp only [s]
  rw [map_add, map_smul, smul_eq_mul, (div_mul_cancel₀ (-f (J Z hf.zero)) (show f (J Y hz) ≠ 0 from hn.ne)), add_neg_cancel]

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
