import Langlands.Representation.RealReductive.CayleyLeviComponents
import Langlands.Representation.RealReductive.CompactCharacterIdentityComponent

/-! # The Levi component sum in the adjacent chamber identity -/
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

universe u v w i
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

/-- Sum of connected character values indexed by the quotient by the central extension. -/
def wallLeviComponentSum (θ : H → ℂ) (x : H) : ℂ :=
  letI : (H).Normal := (compactCartanIdentityComponent Q.zeroLevi).1
  letI : (U).Normal := P.wallLeviExtension_normal hh ht Q hQ
  ∑ᶠ q, θ ((normalSubgroupConjugation H (compactNormalizerRep hB hU q)).symm x)

variable [ConnectedSpace G]

include hα ha hg in
set_option maxHeartbeats 1800000 in
theorem wallLeviComponentSum_formula (ha' : R.IsPositiveSystem k Δ₂)
    (θ : H → ℂ) (hθ : (D).IsCompactCartanCharacterFormula (Q.zeroLevi.identityComponentCartan B)
      (F (L lam)) (F '' (V : Set _)) (fun z => θ z.val))
    (y : B) (x : H) (hx : Q.zeroLevi.exp y = x.val) (hr : Q.zeroLevi.IsRegular x.val) :
    Q.zeroLevi.fullCompactCharacterSum B V (L lam) y =
      (Real.sqrt |Q.zeroLevi.weylDiscriminant x.val| : ℂ) * P.wallLeviComponentSum hh ht Q hQ θ x := by
  let : (H).Normal := (compactCartanIdentityComponent Q.zeroLevi).1
  let : (U).Normal := P.wallLeviExtension_normal hh ht Q hQ
  let : Finite (M ⧸ U) := P.wallLeviExtension_finite hh ht Q hQ
  refine fullCompactCharacterSum_eq_connected hB V (L lam) θ
    (P.wallLeviPositiveRoots_isPositiveSystem hh hα ht Q hQ ha hg) hθ hU ?_
    (P.mem_wallLeviExtension_of_fixes hh hα ht Q hQ ha hg ha') y x hx hr
  intro a haU
  obtain ⟨c,hc,he⟩ := P.exists_adjoint_eq_of_mem_wallLeviExtension hh ht Q hQ a haU
  exact ⟨c,hc,fun z => congrArg (fun f => f (z : Q.zeroLevi.lieAlgebra)) he⟩

variable {δ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup}
  (hd : Q.IsBasicData δ 0) (μM : Measure Q.zeroLevi.zeroGroup) [μM.IsHaarMeasure]
  {χM : Q.zeroLevi.splitComponent →* ℂˣ} {Θδ : Q.zeroLevi.zeroGroup → ℂ}
  (hδ : IsRegularCharacterFunction (R := Q.zeroLevi) δ χM μM Θδ)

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
theorem inducedCharacter_eq_adjacent_of_connected
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hΘ₁ : IsLocalRegularTraceDensity δ₁ χ₁ μ Θ₁) (hΘ₂ : IsLocalRegularTraceDensity δ₂ χ₂ μ Θ₂)
    (hact : ∀ v : δ.Space, δ.action C v = wallResidualSign S β lam • v)
    (θ : H → ℂ) (hθ : (D).IsCompactCartanCharacterFormula (Q.zeroLevi.identityComponentCartan B)
      (F (L lam)) (F '' (V : Set _)) (fun z => θ z.val))
    (hsum : ∀ x : H, Q.zeroLevi.IsRegular x.val →
      Θδ (Q.zeroLeviZeroGroupEquiv.symm x.val) = P.wallLeviComponentSum hh ht Q hQ θ x) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      Θ (g (P.splitWallChart (z,t))) =
        Θ₁ (rankOneRayPoint b P.coroot (z,t)) + Θ₂ (rankOneRayPoint b P.coroot (z,t)) := by
  apply P.inducedCharacter_eq_adjacent_of_fullCompact hh hα ht Q hQ hg hb hd μM hδ hχ μ hΘ μH
    hR hβ hn h₁ h₂ hΘ₁ hΘ₂ hact
  intro y hr
  let x : H := ⟨Q.zeroLevi.exp y, Q.zeroLevi.exp_mem_connectedComponentOfOne _⟩
  exact (congrArg ((Real.sqrt |Q.zeroLevi.weylDiscriminant x.val| : ℂ) * ·) (hsum x hr)).trans
    (P.wallLeviComponentSum_formula hh hα ht Q hQ h₁.2.2.1 hg h₂.2.2.1 θ hθ y x rfl hr).symm

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
