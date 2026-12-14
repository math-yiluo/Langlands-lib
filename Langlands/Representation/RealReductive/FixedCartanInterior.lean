import Langlands.Representation.RealReductive.CartanWallContinuation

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
local notation "L" => R.splitCartanInclusion 𝔱
local notation "F" => (𝔱 →ₗ[ℝ] ℂ)
variable {k : R.cartanSubgroup 𝔱} {d Z : ↥(𝔱.toSubmodule ⊓ R.pSpace)}
  {t : Finset (𝔱 →ₗ[ℝ] ℂ)} {β : 𝔱 →ₗ[ℝ] ℂ}
/-- A compact shift with exactly the original fixed real roots left singular. -/
structure IsGenericCartanShift (k l : R.cartanSubgroup 𝔱) (K : 𝔱) : Prop where
  compact : (K : R.lieAlgebra) ∈ R.realKAlgebra
  eq : (l : G) = (k : G) * R.cartanSlice 𝔱 K
  mem : (l : G) ∈ R.maximalCompact
  roots : ∀ β, R.IsCartanRoot 𝔱 β → ((R.cartanRootCharacter 𝔱 β l : ℂ) = 1 ↔ R.IsFixedRealRoot k β)

open private eventually_chamberBasePoint from Langlands.Representation.RealReductive.CartanChamberRay

theorem exists_genericCartanShift (h₀ : R.zeroGroup = ⊤)
    (ht : R.IsThetaStableCartan 𝔱) (hk : (k : G) ∈ R.maximalCompact)
    {U : Set 𝔱} (hU : U ∈ 𝓝 0) : ∃ K ∈ U, ∃ l, R.IsGenericCartanShift k l K := by
  obtain ⟨Y, hy⟩ := eventually_chamberBasePoint ht k 0
  obtain ⟨Y₁, Y₂, h₁, h₂, rfl⟩ := exists_cartan_compact_add_split ht Y
  have htend : Tendsto (fun s : ℝ => s • Y₁) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (continuous_id.smul (continuous_const (y := Y₁))).continuousWithinAt
      (x := (0 : ℝ)) (s := Set.Ioi 0) |>.tendsto
  obtain ⟨s, hs, hu⟩ := (hy.and (htend.eventually hU)).exists
  let K := s • Y₁
  let D := s • Y₂
  have hK : (K : R.lieAlgebra) ∈ R.realKAlgebra := R.realKAlgebra.smul_mem s h₁
  have hD : (D : R.lieAlgebra) ∈ R.pSpace := R.pSpace.smul_mem s h₂
  have he : K + D = s • (Y₁ + Y₂) := (smul_add _ _ _).symm
  have hm : (K : R.lieAlgebra) ∈ R.lieZeroGroup :=
    (R.mem_lieZeroGroup_iff_exp _).mpr (by rw [h₀]; trivial)
  let y := cartanExponential ht (Multiplicative.ofAdd ⟨K, K.property, hm⟩)
  refine ⟨K, hu, k * y, hK, rfl, R.maximalCompact.mul_mem hk (R.exp_mem_maximalCompact hK), ?_⟩
  intro β hb
  rw [map_mul, Units.val_mul, cartanRootCharacter_eq_exp_of_coe_eq_exp ht hb K y rfl]
  have hr := cartanRoot_re_eq_zero_of_mem_realKAlgebra ht hb K hK
  constructor
  · intro h
    by_contra hn
    apply (hs β hb).1 hn
    rw [← he, map_add, Complex.add_im, cartanRoot_im_eq_zero_of_mem_pSpace ht hb D hD, add_zero,
      show ((β K).im : ℂ) * Complex.I = β K by simpa [hr] using Complex.re_add_im (β K)]
    exact h
  · intro h
    rw [h.2, Units.val_one, one_mul, show β K = 0 from Complex.ext hr (h.1.2 _), Complex.exp_zero]

/-- The open chamber in split coordinates determined by the fixed real roots. -/
def fixedOpenChamber (k : R.cartanSubgroup 𝔱) (d : ↥S) : Set ↥S :=
  {Y | ∀ β ∈ R.fixedPositiveRoots k d, 0 < R.cartanSplitRoot 𝔱 β Y}

theorem convex_fixedOpenChamber (k : R.cartanSubgroup 𝔱) (d : ↥S) :
    Convex ℝ (R.fixedOpenChamber k d) := by
  intro X hx Y hy a b ha hb he β hβ
  exact convex_halfSpace_gt (R.cartanSplitRoot 𝔱 β).isLinear 0 (hx β hβ) (hy β hβ) ha hb he

theorem IsGenericCartanShift.regular {l : R.cartanSubgroup 𝔱} {K : 𝔱}
    (hl : R.IsGenericCartanShift k l K) (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (hg : R.IsRegular ((k : G) * R.exp d.val)) {Y : ↥S} (hy : Y ∈ R.fixedOpenChamber k d) :
    R.IsRegular ((k : G) * R.cartanSlice 𝔱 (K + L Y)) := by
  rw [R.cartanSlice_add 𝔱 ht.1, ← mul_assoc, ← hl.eq, isRegular_mul_cartanSlice_iff h₀ ht]
  intro β hb he
  obtain ⟨hf, hz⟩ := (fixed_root_split_translate ht hl.mem hl.roots hb).mp he
  rcases (hf.split_ne_zero h₀ ht hg).lt_or_gt with hp | hp
  · have hn := hy (-β) ⟨hf.neg ht, by
      rw [cartanSplitRoot_apply, LinearMap.neg_apply, Complex.neg_re, neg_pos]; exact hp⟩
    rw [cartanSplitRoot_apply, LinearMap.neg_apply, Complex.neg_re, neg_pos] at hn
    exact hn.ne hz
  exact (hy β ⟨hf,hp⟩).ne' hz

namespace RealCartanRootTriple
variable (P : R.RealCartanRootTriple 𝔱 α)

def splitCoroot : ↥S :=
  ⟨P.coroot, P.coroot.property, R.mem_pSpace.mpr (congrArg Subtype.val P.daggerLie_coroot)⟩

theorem eventually_mem_fixedOpenChamber (ht : R.IsThetaStableCartan 𝔱)
    (hb : R.IsFixedWallBasis k d t) (hf : R.IsFixedCartanFacet t α Z) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), Z + s • P.splitCoroot ∈ R.fixedOpenChamber k d := by
  have hfin : (R.fixedPositiveRoots k d).Finite :=
    (finite_cartanRoots ht.1).subset fun _ h => h.1.1.1
  have hz : ∀ γ ∈ t, 0 ≤ R.cartanSplitRoot 𝔱 γ Z := by
    intro γ hγ
    by_cases h : γ = α
    · rw [h, hf.zero]
    exact (hf.strict γ hγ h).le
  change ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ β ∈ R.fixedPositiveRoots k d,
    0 < R.cartanSplitRoot 𝔱 β (Z + s • P.splitCoroot)
  refine hfin.eventually_all.mpr ?_
  intro β hβ
  rcases (hb.defines Z hz β hβ).eq_or_lt with he | hp
  · have he' : R.cartanSplitRoot 𝔱 α P.splitCoroot = 2 := P.coroot_value
    rcases hf.eq_or_neg hb ht hβ he.symm with rfl | rfl
    · filter_upwards [self_mem_nhdsWithin] with s hs
      rw [map_add, map_smul, smul_eq_mul, hf.zero, zero_add, he']
      exact mul_pos hs (by norm_num)
    have hn := hβ.2
    rw [cartanSplitRoot_apply, LinearMap.neg_apply, Complex.neg_re, neg_pos] at hn
    exact ((hb.positive α hf.mem).2.not_gt hn).elim
  have h : Continuous (fun s : ℝ => R.cartanSplitRoot 𝔱 β Z + s * R.cartanSplitRoot 𝔱 β P.splitCoroot) := by
    fun_prop
  have hp' : 0 < R.cartanSplitRoot 𝔱 β Z + 0 * R.cartanSplitRoot 𝔱 β P.splitCoroot := by
    rw [zero_mul, add_zero]; exact hp
  filter_upwards [(h.continuousAt.eventually (lt_mem_nhds hp')).filter_mono nhdsWithin_le_nhds] with s hs
  rw [map_add, map_smul, smul_eq_mul]
  exact hs

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
