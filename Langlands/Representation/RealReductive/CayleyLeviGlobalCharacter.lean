import Langlands.Representation.RealReductive.FiniteIndexCharacterSupport
import Langlands.Representation.RealReductive.CayleyLeviSeries
import Langlands.Representation.RealReductive.CartanSliceUniformBound

/-! # Component formula on the full Cayley Levi -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Filter
open scoped Classical ContDiff Manifold Topology
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] connectedComponentNormal

universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

/-- At each regular point, there is local vanishing or a central translate of
an identity-component formula with fixed compact conjugators. -/
def HasCentralComponentSum (R : RealReductiveGroup 𝔸 G) (Φ : G → ℂ)
    (ψ : Subgroup.connectedComponentOfOne G → ℂ) : Prop :=
  ∃ (J : Type v) (_ : Fintype J) (r : J → R.maximalCompact),
    ∀ m : G, R.IsRegular m → (∀ᶠ g in 𝓝 m, Φ g = 0) ∨
      ∃ z ∈ Subgroup.center G, z⁻¹ * m ∈ Subgroup.connectedComponentOfOne G ∧
        ∃ a : ℂ, ∀ x : Subgroup.connectedComponentOfOne G, R.IsRegular (x : G) →
          Φ (z * (x : G)) = a * ∑ j : J,
            ψ ((normalSubgroupConjugation (Subgroup.connectedComponentOfOne G) (r j : G)).symm x)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem scalar_zpowers_of_involution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (π : G →* (E →L[ℂ] E)) {c : G} (hc : c ^ 2 = 1)
    {a : ℂ} (ha : ∀ v, π c v = a • v) {z : G} (hz : z ∈ Subgroup.zpowers c) :
    ∃ b : ℂ, ∀ v, π z v = b • v := by
  obtain ⟨n,rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have he (r : ℤ) : c ^ (2 * r) = 1 := by rw [zpow_mul, zpow_ofNat, hc, one_zpow]
  rcases Int.even_or_odd n with ⟨r,hr⟩ | ⟨r,hr⟩
  · rw [hr, ← two_mul, he, map_one]
    exact ⟨1,fun v => (one_smul ℂ v).symm⟩
  · rw [hr, zpow_add, he, one_mul, zpow_one]
    exact ⟨a,ha⟩

open private localDensity_of_fullSlice from Langlands.Representation.RealReductive.CayleyLeviSeries

namespace RealCartanRootTriple
attribute [local instance] wallLeviExtension_normal
variable {h : LieSubalgebra ℝ R.lieAlgebra}
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "C" => P.wallLeviSign hh ht Q hQ
local notation "M" => Q.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "U" => P.wallLeviExtension hh ht Q hQ
local notation "D" => Q.zeroLevi.identityComponent
local notation "hB" => Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ
local notation "hU" => P.connectedComponent_le_wallLeviExtension hh ht Q hQ
local notation "t₁" => Q.zeroLevi.identityComponentCartanSubalgebra B
local notation "r₀" => compactNormalizerRep hB hU
local notation "hM" => Q.zeroLevi.lieSplitComponent_eq_bot_of_isCompactCartan hB
local notation "hD" => Q.zeroLevi.component_zeroGroup_top_of_lieSplitComponent_eq_bot hM

variable [MeasurableSpace G] [BorelSpace G]
  {μ : Measure Q.zeroLevi.zeroGroup} [μ.IsHaarMeasure]
  {χ : Q.zeroLevi.splitComponent →* ℂˣ} {Θ : Q.zeroLevi.zeroGroup → ℂ}
local notation "ν" => Q.zeroLevi.componentSliceMeasure Q.zeroLevi_zeroGroup_eq_top μ

set_option maxHeartbeats 650000 in
/-- The normalized character of the wall series is obtained component by component
from the normalized character of the prescribed connected discrete series. -/
theorem exists_centralComponentSum_of_wallLeviSeries [Fintype (M ⧸ U)]
    {S : Finset (k →ₗ[ℝ] ℂ)} {β lam : k →ₗ[ℝ] ℂ} {δ : HilbertRepresentation.{v,w} M}
    (hw : P.IsWallLeviSeries hh ht Q hQ μ S β lam δ)
    (hΘ : IsRegularCharacterFunction (R := Q.zeroLevi) δ χ μ Θ) :
    ∃ (σ : HilbertRepresentation.{v,w} H)
      (_ : (D).IsDiscreteSeriesOfParameter t₁ (P.wallLeviConnectedParameter hh Q hQ lam) ν σ)
      (η : (D).splitComponent →* ℂˣ) (θ : (D).zeroGroup → ℂ),
      IsRegularCharacterFunction (R := D) σ η ν θ ∧
      (D).IsDiscreteSeriesCharacterFormula t₁ (P.wallLeviConnectedParameter hh Q hQ lam) θ ∧
      Q.zeroLevi.HasCentralComponentSum (Q.normalizedZeroLeviCharacter Θ) (fun x : H =>
        (Real.sqrt |(D).weylDiscriminant x| : ℂ) * θ (((D).fullSliceEquiv hD).symm x)) := by
  obtain ⟨σ,hσ,π,hπ,hc,e,he⟩ := hw
  obtain ⟨η,θ,hθ,hf⟩ := hσ.2.2.2.2.2.2
  let r (j : M ⧸ U) : Q.zeroLevi.maximalCompact := ⟨r₀ j,(compactNormalizerRep_spec hB hU j).2.1⟩
  refine ⟨σ,hσ,η,θ,hθ,hf, M ⧸ U, inferInstance, r, ?_⟩
  intro m hm
  by_cases hu : m ∈ U
  · right
    have hz : Subgroup.zpowers C ≤ Subgroup.center M :=
      Subgroup.zpowers_le.mpr (P.wallLeviSign_mem_center hh ht Q hQ)
    let : (Subgroup.zpowers C).Normal := Subgroup.normal_of_le_center hz
    obtain ⟨y,hy,z,hz',rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hu
    have hact := P.wallLeviSign_action_of_induced hh ht Q hQ (δ := δ) π hc e he
    obtain ⟨a,ha⟩ := scalar_zpowers_of_involution δ.action (P.wallLeviSign_sq hh ht Q hQ) hact hz'
    refine ⟨z,hz hz',?_,a,?_⟩
    · rwa [Subgroup.mem_center_iff.mp (hz hz') y, inv_mul_cancel_left]
    intro x hx
    rw [Q.normalizedZeroLeviCharacter_mul_of_mem_center hM hΘ (hz hz') ha hx]
    congr 1
    have hl := localDensity_of_fullSlice hD ((D).lieSplitComponent_eq_bot_of_isCompactCartan hσ.1) hθ
    have hs := P.wallLeviComponentSum_eq_of_induced hh ht Q hQ μ hΘ σ π hπ e he _ hl x hx
    rw [ParabolicPair.normalizedZeroLeviCharacter, hs, wallLeviComponentSum,
      finsum_eq_sum_of_fintype, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [Function.comp_apply]
    rw [Q.zeroLevi.weylDiscriminant_identityComponent, normalSubgroupConjugation_symm_coe,
      ← Q.zeroLevi.weylDiscriminant_conjugate (r j : M)⁻¹ x.val, inv_inv]
  · left
    have ho : IsOpen (U : Set M) := (U).isOpen_of_mem_nhds (Filter.mem_of_superset
      (Q.zeroLevi.isOpen_connectedComponentOfOne.mem_nhds (H).one_mem) hU)
    filter_upwards [Q.zeroLevi.isOpen_regularSet.mem_nhds hm,
      (U).isClosed_of_isOpen ho |>.isOpen_compl.mem_nhds hu] with x hx hn
    have heq := Q.zeroLevi.regularCharacter_eq_zero_off_finiteIndexModel
      Q.zeroLevi_zeroGroup_eq_top hM hΘ U ho π ⟨e,he⟩ hx hn
    change Θ (Q.zeroLeviZeroGroupEquiv.symm x) = 0 at heq
    rw [ParabolicPair.normalizedZeroLeviCharacter, heq, mul_zero]

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
