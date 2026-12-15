import Langlands.Representation.RealReductive.CayleyLeviCenter
import Langlands.Representation.RealReductive.CayleyLeviSign
import Langlands.Representation.RealReductive.FullSliceLocalTraceCovariance
import Langlands.Representation.RealReductive.CentralAdjoint

/-! # The inducing character on the compact tangent of a Cayley wall -/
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

namespace ParabolicPair

variable (Q : ParabolicPair R)

set_option maxHeartbeats 1200000 in
theorem normalizedZeroLeviCharacter_mul_of_mem_center
    (hs : Q.zeroLevi.lieSplitComponent = ⊥)
    {δ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup}
    {μM : Measure Q.zeroLevi.zeroGroup} [μM.IsHaarMeasure]
    {χM : Q.zeroLevi.splitComponent →* ℂˣ} {Θδ : Q.zeroLevi.zeroGroup → ℂ}
    (hδ : IsRegularCharacterFunction (R := Q.zeroLevi) δ χM μM Θδ)
    {c : Q.zeroLeviSubgroup} (hc : c ∈ Subgroup.center Q.zeroLeviSubgroup)
    {a : ℂ} (ha : ∀ v : δ.Space, δ.action c v = a • v)
    {x : Q.zeroLeviSubgroup} (hx : Q.zeroLevi.IsRegular x) :
    Q.normalizedZeroLeviCharacter Θδ (c * x) = a * Q.normalizedZeroLeviCharacter Θδ x := by
  have hl : IsLocalRegularTraceDensity (R := Q.zeroLevi) δ χM μM
      (Θδ ∘ Q.zeroLeviZeroGroupEquiv.symm) := by
    refine ⟨hδ.1.comp Q.zeroLeviZeroGroupEquiv.symm.continuous.continuousOn (fun _ h => h), ?_⟩
    intro y hy
    refine ⟨⟨_, Q.zeroLevi.isOpen_regularSet⟩, hy, Subset.rfl, fun f _ => ?_⟩
    exact ⟨hδ.2.1 _ f.property, hδ.2.2 _ f.property⟩
  have he := Q.zeroLevi.localRegularTraceDensity_mul_of_mem_center Q.zeroLevi_zeroGroup_eq_top
    hs hl c hc a ha hx
  rw [normalizedZeroLeviCharacter, normalizedZeroLeviCharacter,
    Q.zeroLevi.weylDiscriminant_mul_of_mem_center hc, mul_left_comm a]
  exact congrArg (_ * ·) he

theorem zeroLevi_isRegular_of_split_mul (hR : R.IsConnectedRealPoints)
    (m : Q.zeroLeviSubgroup) (X : Q.splitPart)
    (hr : R.IsRegular ((m : G) * (Q.splitPartExp X : G))) : Q.zeroLevi.IsRegular m := by
  let l : Q.leviSubgroup := ⟨m, Q.zeroLeviSubgroup_le_leviSubgroup m.property⟩
  let z := l * Q.splitPartExp X
  have hm : Q.zeroLeviPart z = m := Subtype.ext (Q.zeroLeviPart_mul_splitPartExp_of_mem
    (m := l) m.property X)
  rw [← hm, ← Q.leviGroup_isRegular_iff]
  have hne : |R.weylDiscriminant (z : G)| ≠ 0 := abs_ne_zero.mpr hr
  rw [Q.abs_weylDiscriminant_levi hR z] at hne
  exact abs_ne_zero.mp (right_ne_zero_of_mul hne)

end ParabolicPair
namespace RealReductiveGroup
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
variable {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)
local notation "Z" => rankOneRootKernel α
local notation "T" => P.inverseCayleyTangent (And.left hh)
local notation "N" => P.inverseCayleyNormal (And.left hh)
local notation "m" => P.wallZeroLeviPoint hh hα hb ht Q hQ
local notation "g" => P.wallCartanPoint hh ht b
local notation "C" => P.wallLeviSign hh ht Q hQ

/-- Exponential of the common wall tangent in the norm-one Levi. -/
def wallLeviExponential (x : Z) : Q.zeroLeviSubgroup :=
  Q.zeroLevi.exp ((A).symm x : Q.zeroLevi.lieAlgebra)

local notation "E" => P.wallLeviExponential hh hα ht Q hQ

theorem coe_wallLeviExponential (x : Z) : (E x : G) = R.exp (T x : R.lieAlgebra) := by
  rw [wallLeviExponential, ← P.exp_wallLeviTangent hh hα ht Q hQ, wallLeviTangent,
    LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]

variable [ConnectedSpace G]

theorem wallZeroLeviPoint_eq_sign_mul (u : Z) (n : ℤ)
    (hx : R.exp ((T u + n • (Real.pi • N) : k) : R.lieAlgebra) = (b : G)) (z : Z) :
    m z = C ^ n * E (u + z) := by
  rw [← Subgroup.mem_center_iff.mp ((Subgroup.center _).zpow_mem
    (P.wallLeviSign_mem_center hh ht Q hQ) n) (E (u + z))]
  apply Subtype.ext
  rw [P.wallZeroLeviPoint_eq hh hα hb ht Q hQ u n hx, Subgroup.coe_mul,
    P.coe_wallLeviExponential, Subgroup.coe_zpow, P.coe_wallLeviSign]

include hb in
set_option maxHeartbeats 1800000 in
theorem eventually_regular_wallLeviExponential (hR : R.IsConnectedRealPoints)
    (u : Z) (n : ℤ) (hx : R.exp ((T u + n • (Real.pi • N) : k) : R.lieAlgebra) = (b : G)) :
    ∀ᶠ z : Z in 𝓝 0, Q.zeroLevi.IsRegular (E (u + z)) := by
  filter_upwards [P.eventually_regular_wallCartanPoint hh hα hb ht] with z hz
  have hr := hz 1 one_pos
  rw [P.wallCartanPoint_splitWallChart hh hα hb ht Q hQ] at hr
  have hm := Q.zeroLevi_isRegular_of_split_mul hR (m z) ((1 : ℝ) • P.corootInSplitPart Q hQ) hr
  rw [P.wallZeroLeviPoint_eq_sign_mul hh hα ht Q hQ hb u n hx,
    Q.zeroLevi.isRegular_mul_iff_of_mem_center ((Subgroup.center _).zpow_mem
      (P.wallLeviSign_mem_center hh ht Q hQ) n)] at hm
  exact hm

variable {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
local notation "Δ₁" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) S : Finset _) : Set (k →ₗ[ℝ] ℂ))

variable {δ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup}
  (hd : Q.IsBasicData δ 0) (μM : Measure Q.zeroLevi.zeroGroup) [μM.IsHaarMeasure]
  {χM : Q.zeroLevi.splitComponent →* ℂˣ} {Θδ : Q.zeroLevi.zeroGroup → ℂ}
  (hδ : IsRegularCharacterFunction (R := Q.zeroLevi) δ χM μM Θδ)

omit [ConnectedSpace G] in
private theorem action_zpow_of_sq {c : Q.zeroLeviSubgroup} {a : ℂ} (hc : c ^ 2 = 1)
    (ha : a ^ 2 = 1) (hact : ∀ v : δ.Space, δ.action c v = a • v)
    (n : ℤ) (v : δ.Space) : δ.action (c ^ n) v = a ^ n • v := by
  have hne : a ≠ 0 := by rintro rfl; norm_num at ha
  have he (r : ℤ) : c ^ (2 * r) = 1 ∧ a ^ (2 * r) = 1 := by
    rw [zpow_mul, zpow_mul, zpow_ofNat, zpow_ofNat, ha, hc, one_zpow, one_zpow]
    exact ⟨rfl, rfl⟩
  rcases Int.even_or_odd n with ⟨r,hk⟩ | ⟨r,hk⟩
  · rw [hk, ← two_mul, (he r).1, (he r).2, one_smul, map_one]
    rfl
  · rw [hk, zpow_add, zpow_add₀ hne, (he r).1, (he r).2, one_mul, one_mul, zpow_one, zpow_one]
    exact hact v

include hδ hb in
set_option maxHeartbeats 1600000 in
theorem normalizedZeroLeviCharacter_wall (hR : R.IsConnectedRealPoints)
    (u : Z) (n : ℤ) (hx : R.exp ((T u + n • (Real.pi • N) : k) : R.lieAlgebra) = (b : G))
    {a : ℂ} (ha : a ^ 2 = 1) (hact : ∀ v : δ.Space, δ.action C v = a • v) :
    ∀ᶠ z : Z in 𝓝 0, Q.normalizedZeroLeviCharacter Θδ (m z) =
      a ^ n * Q.normalizedZeroLeviCharacter Θδ (E (u + z)) := by
  have hs := Q.zeroLevi.lieSplitComponent_eq_bot_of_isCompactCartan
    (Q.zeroLeviCartan_isCompactCartan zeroLeviLieAlgebra hh hQ)
  filter_upwards [P.eventually_regular_wallLeviExponential hh hα ht Q hQ hb hR u n hx] with z hz
  rw [P.wallZeroLeviPoint_eq_sign_mul hh hα ht Q hQ hb u n hx]
  exact Q.normalizedZeroLeviCharacter_mul_of_mem_center hs hδ
    ((Subgroup.center _).zpow_mem (P.wallLeviSign_mem_center hh ht Q hQ) n)
    (action_zpow_of_sq Q (P.wallLeviSign_sq hh ht Q hQ) ha hact n) hz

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
theorem inducedCharacter_eq_adjacent_of_fullCompact
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hΘ₁ : IsLocalRegularTraceDensity δ₁ χ₁ μ Θ₁) (hΘ₂ : IsLocalRegularTraceDensity δ₂ χ₂ μ Θ₂)
    (hact : ∀ v : δ.Space, δ.action C v = wallResidualSign S β lam • v)
    (hfull : ∀ y : B, Q.zeroLevi.IsRegular (Q.zeroLevi.exp y) →
      Q.normalizedZeroLeviCharacter Θδ (Q.zeroLevi.exp y) =
        Q.zeroLevi.fullCompactCharacterSum B V (L lam) y) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      Θ (g (P.splitWallChart (z,t))) =
        Θ₁ (rankOneRayPoint b P.coroot (z,t)) + Θ₂ (rankOneRayPoint b P.coroot (z,t)) := by
  obtain ⟨u,n,hx⟩ := P.exists_wallLogarithm hh hα hb ht
  have hs := wallResidualSign_sq (connectedRealPointsInnerType 𝔸 G R hR) ht h₁.2.2.1 h₁.2.1
  filter_upwards [P.inducedCharacter_eq_adjacent_iff_fullCompact hh hα ht Q hQ hg hb hd μM hδ
      hχ μ hΘ μH hR hβ hn h₁ h₂ hΘ₁ hΘ₂ u n hx,
    P.eventually_regular_wallLeviExponential hh hα ht Q hQ hb hR u n hx,
    P.normalizedZeroLeviCharacter_wall hh hα ht Q hQ hb μM hδ hR u n hx hs hact] with z hi hr he
  intro t ht'
  exact (hi t ht').mpr (he.trans (congrArg (_ * ·) (hfull ((A).symm (u + z)) hr)))

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
