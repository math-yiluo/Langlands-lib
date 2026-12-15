import Langlands.Representation.RealReductive.CayleyLeviDimension
import Langlands.Representation.RealReductive.CayleyLeviNormalizer
import Langlands.Representation.RealReductive.ParabolicSymmetricDecomposition
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.CayleyWallInduction
import Langlands.Representation.RealReductive.CayleyLeviClasses

/-! # The character sign and the full compact Weyl sum on the Cayley Levi -/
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
namespace RealReductiveGroup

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

open Module

/-- Signed normalized character expression summed over the distinct actions of the
full compact normalizer, with the usual `finsum` convention. -/
def fullCompactCharacterSum (R : RealReductiveGroup 𝔸 G) (t : LieSubalgebra ℝ R.lieAlgebra)
    (V : Finset (t →ₗ[ℝ] ℂ)) (lam : t →ₗ[ℝ] ℂ) (x : t) : ℂ :=
  (-1 : ℂ) ^ ((finrank ℝ R.pSpace - finrank ℝ R.lieSplitComponent) / 2) *
    ∑ᶠ d ∈ {d | R.IsFullCompactCartanAction t d}, normalizedCompactCharacterTerm V lam (d x)

variable {h : LieSubalgebra ℝ R.lieAlgebra}
namespace RealCartanRootTriple
variable {α : h →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1)) (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "B" => Q.zeroLeviCartan zeroLeviLieAlgebra h
local notation "A" => P.wallLeviCartanEquiv hh hα ht Q hQ
variable {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)}
  {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
  (ha : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert β S : Finset _) : Set _))
  (hg : R.compactCartanCorootGenerator β = P.inverseCayleyNormal hh.1)
local notation "V" => P.wallLeviPositiveRoots hh Q hQ S β
local notation "L" => P.wallLeviForm hh Q hQ
local notation "q" => ((finrank ℝ R.pSpace - finrank ℝ R.lieSplitComponent) / 2)
local notation "qM" => ((finrank ℝ Q.zeroLevi.pSpace - finrank ℝ Q.zeroLevi.lieSplitComponent) / 2)
variable (hc : R.IsPositiveSystem (P.inverseCayleyCartan hh.1) ((insert (-β) S : Finset _) : Set _))

include hα ht hQ ha hg hc in
theorem wallRelativeQ_eq (hI : R.IsInnerType) (hs : β ∉ S) (hn : -β ∉ S) :
    q = qM + wallRelativeQ S β := by
  have ht' := Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ
  rw [R.lieSplitComponent_eq_bot_of_isCompactCartan ht,
    Q.zeroLevi.lieSplitComponent_eq_bot_of_isCompactCartan ht', finrank_bot, finrank_bot]
  have hdim := P.finrank_wall_zeroLevi hh hα ht Q hQ ha hg hI hs hn hc
  have hspl : finrank ℝ Q.splitPart = 1 := by
    rw [P.splitPart_eq_corootSpan_of_compact hh ht Q hQ, finrank_span_singleton]
    intro hz
    have he : P.coroot = 0 := Subtype.ext (Subtype.ext hz)
    simpa [he] using P.coroot_value
  rw [Q.finrank_parabolic_lieAlgebra, hspl] at hdim
  rw [Q.finrank_parabolic_pSpace, hspl]
  omega

include hα ht hQ ha hg hc in
theorem wall_sign_eq_levi (hI : R.IsInnerType) (hs : β ∉ S) (hn : -β ∉ S) :
    -((-1 : ℂ) ^ q) * (-1 : ℂ) ^ (wallPairedRoots S β).card = (-1 : ℂ) ^ qM := by
  rw [P.wallRelativeQ_eq hh hα ht Q hQ ha hg hc hI hs hn, wallRelativeQ, pow_add, pow_succ]
  have he : ((-1 : ℂ) ^ (wallPairedRoots S β).card) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  linear_combination (-1 : ℂ) ^ qM * he

variable [ConnectedSpace G] [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]
include ha hg hc in
set_option maxHeartbeats 1600000 in
theorem wallKernelSum_signed (hI : R.IsInnerType) (hs : β ∉ S) (hn : -β ∉ S)
    (lam : k →ₗ[ℝ] ℂ) (z : rankOneRootKernel α) (n : ℤ) :
    -((-1 : ℂ) ^ q) * ((-1 : ℂ) ^ (wallPairedRoots S β).card * wallResidualSign S β lam ^ n) *
      P.wallKernelSum hh ht S β lam z = wallResidualSign S β lam ^ n *
        Q.zeroLevi.fullCompactCharacterSum B V (L lam) ((A).symm z) := by
  have he : {d | Q.zeroLevi.IsFullCompactCartanAction B d} =
      ↑(P.wallLeviActions hh hα ht Q hQ β) := by
    ext d
    exact (P.mem_wallLeviActions_iff hh hα ht Q hQ ha hg hc d).symm
  rw [← mul_assoc, P.wall_sign_eq_levi hh hα ht Q hQ ha hg hc hI hs hn,
    P.wallKernelSum_eq_actions hh hα ht Q hQ ha hg hc, fullCompactCharacterSum, he,
    finsum_mem_coe_finset, mul_comm _ (wallResidualSign S β lam ^ n), mul_assoc]

variable {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)
local notation "Z" => rankOneRootKernel α
local notation "T" => P.inverseCayleyTangent (And.left hh)
local notation "N" => P.inverseCayleyNormal (And.left hh)
local notation "m" => P.wallZeroLeviPoint hh hα hb ht Q hQ
local notation "g" => P.wallCartanPoint hh ht b
variable {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
local notation "Δ₁" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) S : Finset _) : Set (k →ₗ[ℝ] ℂ))

variable {δ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup}
  (hd : Q.IsBasicData δ 0) (μM : Measure Q.zeroLevi.zeroGroup) [μM.IsHaarMeasure]
  {χM : Q.zeroLevi.splitComponent →* ℂˣ} {Θδ : Q.zeroLevi.zeroGroup → ℂ}
  (hδ : IsRegularCharacterFunction (R := Q.zeroLevi) δ χM μM Θδ)
  {χ : R.splitComponent →* ℂˣ}
  (hχ : ∀ (a : R.splitComponent) (v : (Q.normalizedInduction δ 0).Space),
    (Q.normalizedInduction δ 0).action (a : G) v = (↑((χ a)⁻¹) : ℂ) • v)
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
  (hΘ : IsRegularCharacterFunction (R := R) (Q.normalizedInduction δ 0) χ μ Θ)
  (μH : Measure (R.cartanSubgroup h)) [μH.IsHaarMeasure]

  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  {χ₁ χ₂ : R.splitComponent →* ℂˣ} {δ₁ δ₂ : HilbertRepresentation.{v,w} G}
  {Θ₁ Θ₂ : G → ℂ}

include hd hδ hχ hΘ μH hg in
set_option maxHeartbeats 2400000 in
/-- The local comparison is equivalent to the compact Levi sum twisted by the
value at the coroot half-period. -/
theorem inducedCharacter_eq_adjacent_iff_fullCompact
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hΘ₁ : IsLocalRegularTraceDensity δ₁ χ₁ μ Θ₁) (hΘ₂ : IsLocalRegularTraceDensity δ₂ χ₂ μ Θ₂)
    (u : Z) (n : ℤ) (hx : R.exp ((T u + n • (Real.pi • N) : k) : R.lieAlgebra) = (b : G)) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      (Θ (g (P.splitWallChart (z,t))) =
        Θ₁ (rankOneRayPoint b P.coroot (z,t)) + Θ₂ (rankOneRayPoint b P.coroot (z,t)) ↔
      Q.normalizedZeroLeviCharacter Θδ (m z) =
        wallResidualSign S β lam ^ n * Q.zeroLevi.fullCompactCharacterSum B V (L lam)
          ((A).symm (u + z))) := by
  have hI := connectedRealPointsInnerType 𝔸 G R hR
  filter_upwards [P.inducedCharacter_eq_adjacent_iff hh hα hb ht Q hQ hd μM hδ hχ μ hΘ μH
    hR hβ hn h₁ h₂ hΘ₁ hΘ₂ u n hx] with z hz
  intro t ht'
  rw [hz t ht', P.wallKernelSum_signed hh hα ht Q hQ h₁.2.2.1 hg h₂.2.2.1 hI hβ hn]

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
