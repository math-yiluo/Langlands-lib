import Langlands.Representation.RealReductive.CayleyLeviComponentSum
import Langlands.Representation.RealReductive.IntermediateSubgroupCharacter

/-! # Adjacent chamber characters from finite-index induction on the Cayley Levi -/
open Langlands.Algebra.HarishChandra
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology Classical
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i j
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
namespace RealReductiveGroup
variable {h : LieSubalgebra ℝ R.lieAlgebra}
namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
variable {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}
  {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  (ha : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert β S : Finset _) : Set _))
  (hg : R.compactCartanCorootGenerator β = P.inverseCayleyNormal hh.1)
local notation "V" => P.wallLeviPositiveRoots hh Q hQ S β
local notation "L" => P.wallLeviForm hh Q hQ
variable {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)
local notation "Z" => rankOneRootKernel α
local notation "g" => P.wallCartanPoint hh ht b
local notation "C" => P.wallLeviSign hh ht Q hQ
variable {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
local notation "Δ₁" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "M" => Q.zeroLeviSubgroup
local notation "H" => Subgroup.connectedComponentOfOne M
local notation "U" => P.wallLeviExtension hh ht Q hQ
local notation "F" => connectedCartanForm B
local notation "D" => Q.zeroLevi.identityComponent
local notation "hB" => Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ
local notation "hU" => P.connectedComponent_le_wallLeviExtension hh ht Q hQ


/-- The central sign as an element of the enlarged identity component. -/
def wallLeviExtensionSign : U :=
  ⟨C, (show Subgroup.zpowers C ≤ U from le_sup_right) (Subgroup.mem_zpowers C)⟩

attribute [local instance] wallLeviExtension_normal
local notation "c" => P.wallLeviExtensionSign hh ht Q hQ

variable {δ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup}
  (hd : Q.IsBasicData δ 0) (μM : Measure Q.zeroLevi.zeroGroup) [μM.IsHaarMeasure]
  {χM : Q.zeroLevi.splitComponent →* ℂˣ} {Θδ : Q.zeroLevi.zeroGroup → ℂ}
  (hδ : IsRegularCharacterFunction (R := Q.zeroLevi) δ χM μM Θδ)

include hδ in
set_option maxHeartbeats 1600000 in
theorem wallLeviComponentSum_eq_of_induced [Fintype (M ⧸ U)] [MeasurableSpace G] [BorelSpace G]
    (σ : HilbertRepresentation.{v,j} H) (π : U →* (σ.Space →L[ℂ] σ.Space))
    (hσ : ∀ x : H, π (Subgroup.inclusion hU x) = σ.action x)
    (e : δ.Space ≃ₗᵢ[ℂ] PiLp 2 (fun _ : M ⧸ U => σ.Space))
    (he : ∀ (m : M) v, e (δ.action m v) = finiteIndexInducedAction U π m (e v))
    (θ : H → ℂ) (hθ : IsLocalRegularTraceDensity (R := D) σ 1
      (Q.zeroLevi.componentSliceMeasure Q.zeroLevi_zeroGroup_eq_top μM) θ) :
    ∀ x : H, Q.zeroLevi.IsRegular x.val →
      Θδ (Q.zeroLeviZeroGroupEquiv.symm x.val) = P.wallLeviComponentSum hh ht Q hQ θ x := by
  exact Q.zeroLevi.fullSliceCharacter_eq_intermediateSubgroupCharacterSum
    Q.zeroLevi_zeroGroup_eq_top (Q.zeroLevi.lieSplitComponent_eq_bot_of_isCompactCartan hB)
    hδ U hU σ π hσ e he θ hθ (compactNormalizerRep hB hU)
    (fun q => (compactNormalizerRep_spec hB hU q).1)

theorem wallLeviSign_action_of_induced [Fintype (M ⧸ U)]
    {E : Type j} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (π : U →* (E →L[ℂ] E)) {a : ℂ} (hc : ∀ v, π c v = a • v)
    (e : δ.Space ≃ₗᵢ[ℂ] PiLp 2 (fun _ : M ⧸ U => E))
    (he : ∀ (m : M) v, e (δ.action m v) = finiteIndexInducedAction U π m (e v)) :
    ∀ v : δ.Space, δ.action C v = a • v := by
  intro v
  apply e.injective
  rw [he, map_smul]
  ext q
  have hfix : MulAut.conjNormal q.out c = c := by
    apply Subtype.ext
    change q.out * C * q.out⁻¹ = C
    rw [Subgroup.mem_center_iff.mp (P.wallLeviSign_mem_center hh ht Q hQ), mul_inv_cancel_right]
  change finiteIndexInducedAction U π (c : M) (e v) q = _
  rw [finiteIndexInducedAction_apply_subgroup U π c, hfix, hc]
  rfl

variable [ConnectedSpace G]
variable
  {χ : R.splitComponent →* ℂˣ}
  (hχ : ∀ (a : R.splitComponent) (v : (Q.normalizedInduction δ 0).Space),
    (Q.normalizedInduction δ 0).action (a : G) v = (↑((χ a)⁻¹) : ℂ) • v)
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
  (hΘ : IsRegularCharacterFunction (R := R) (Q.normalizedInduction δ 0) χ μ Θ)
  (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure]

  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  {χ₁ χ₂ : R.splitComponent →* ℂˣ} {δ₁ δ₂ : HilbertRepresentation.{v,w} G}
  {Θ₁ Θ₂ : G → ℂ}

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]
include hd hδ hχ hΘ μH hg hα hb in
set_option maxHeartbeats 2400000 in
theorem inducedCharacter_eq_adjacent_of_induced [Fintype (M ⧸ U)]
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hΘ₁ : IsLocalRegularTraceDensity δ₁ χ₁ μ Θ₁) (hΘ₂ : IsLocalRegularTraceDensity δ₂ χ₂ μ Θ₂)
    (σ : HilbertRepresentation.{v,j} H) (π : U →* (σ.Space →L[ℂ] σ.Space))
    (hσ : ∀ x : H, π (Subgroup.inclusion hU x) = σ.action x)
    (hc : ∀ v, π c v = wallResidualSign S β lam • v)
    (e : δ.Space ≃ₗᵢ[ℂ] PiLp 2 (fun _ : M ⧸ U => σ.Space))
    (he : ∀ (m : M) v, e (δ.action m v) = finiteIndexInducedAction U π m (e v))
    (θ : H → ℂ) (hθ : IsLocalRegularTraceDensity (R := D) σ 1
      (Q.zeroLevi.componentSliceMeasure Q.zeroLevi_zeroGroup_eq_top μM) θ)
    (hform : (D).IsCompactCartanCharacterFormula (Q.zeroLevi.identityComponentCartan B)
      (F (L lam)) (F '' (V : Set _)) (fun z => θ z.val)) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      Θ (g (P.splitWallChart (z,t))) =
        Θ₁ (rankOneRayPoint b P.coroot (z,t)) + Θ₂ (rankOneRayPoint b P.coroot (z,t)) := by
  exact P.inducedCharacter_eq_adjacent_of_connected hh hα ht Q hQ hg hb hd μM hδ hχ μ hΘ μH
    hR hβ hn h₁ h₂ hΘ₁ hΘ₂ (P.wallLeviSign_action_of_induced hh ht Q hQ π hc e he) θ hform
    (P.wallLeviComponentSum_eq_of_induced hh ht Q hQ μM hδ σ π hσ e he θ hθ)

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
