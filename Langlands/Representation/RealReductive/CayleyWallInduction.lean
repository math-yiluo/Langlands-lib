import Langlands.Representation.RealReductive.CayleyInducedCharacter
import Langlands.Representation.RealReductive.AdjacentWallKernel

/-! # Comparing induction at exponent zero with the adjacent limit sum -/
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

namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α

local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "T" => P.inverseCayleyTangent (And.left hh)
local notation "q" => ((Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2)
variable {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)} {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
local notation "N" => P.inverseCayleyNormal (And.left hh)
local notation "J" => R.compactWeylGroup k
variable [ConnectedSpace G] (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1))
variable {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
local notation "Δ₁" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) S : Finset _) : Set (k →ₗ[ℝ] ℂ))

variable (Q : ParabolicPair R)
  (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)

/-- Translation of the split Cartan by a wall element, with values in the Cartan subgroup. -/
def wallCartanPoint (b : R.cartanSubgroup h) (X : h) : R.cartanSubgroup h :=
  ⟨⟨(b : G) * R.cartanSlice h X, by
      have hmem : ∀ a : G, a ∈ R.zeroGroup := by
        rw [R.zeroGroup_eq_top_of_isCompactCartan ht]; exact fun a => Subgroup.mem_top a
      exact hmem _⟩,
    R.mem_cartanSubgroup.mpr (R.adjoint_mul_cartanSlice_fixes hh.1
      (R.mem_cartanSubgroup.mp b.property) X)⟩

include hα hb ht in
theorem wall_mem_maximalCompact : (b : G) ∈ R.maximalCompact := by
  obtain ⟨u,n,hx⟩ := P.exists_wallLogarithm hh hα hb ht
  rw [← hx]
  exact R.exp_mem_maximalCompact (ht.2 (T u + n • (Real.pi • N) : k).property)

/-- The compact factor of the ray as an element of the norm-one Levi. -/
def wallZeroLeviPoint (z : Z) : Q.zeroLeviSubgroup :=
  ⟨(b : G) * R.cartanSlice h z.val, by
    let c := P.wallCartanPoint hh ht b z.val
    have hc : (c : G) ∈ R.maximalCompact := R.maximalCompact.mul_mem
      (P.wall_mem_maximalCompact hh hα hb ht) (R.exp_mem_maximalCompact (ht.2 (T z).property))
    exact cartanCompactPart_mem_zeroLeviSubgroup hQ ⟨c.val, c.property, hc⟩⟩

local notation "m" => P.wallZeroLeviPoint hh hα hb ht Q hQ
local notation "g" => P.wallCartanPoint hh ht b

set_option maxHeartbeats 800000 in
theorem commute_wallZeroLeviPoint (z : Z) :
    Commute P.reflectionRepresentative (m z : G) := by
  have hfix : R.adjoint (m z : G) ((Real.pi / 2) • P.compactDirection) =
      (Real.pi / 2) • P.compactDirection :=
    R.adjoint_mul_cartanSlice_fixes ht.1
      (R.mem_cartanSubgroup.mp (P.compactWallPoint hh hα hb).property) (T z) _
      ((k).smul_mem _ (N).property)
  have he := R.exp_adjoint_eq (m z : G) ((Real.pi / 2) • P.compactDirection)
  rw [hfix] at he
  exact eq_mul_inv_iff_mul_eq.mp he

theorem wallZeroLeviPoint_eq (u : Z) (n : ℤ)
    (hx : R.exp ((T u + n • (Real.pi • N) : k) : R.lieAlgebra) = (b : G)) (z : Z) :
    (m z : G) = R.exp (T (u + z) : R.lieAlgebra) * P.corootSign ^ n := by
  change (b : G) * R.cartanSlice k (T z) = _
  rw [← hx, ← P.exp_wallLogarithm hh (u + z) n, map_add]
  change R.cartanSlice k _ * R.cartanSlice k _ = R.cartanSlice k _
  rw [← R.cartanSlice_add _ ht.1, add_right_comm]

theorem wallCartanPoint_splitWallChart (z : Z) (t : ℝ) :
    (g (P.splitWallChart (z,t)) : G) = (m z : G) * R.exp (t • (P.coroot : R.lieAlgebra)) := by
  change (b : G) * R.cartanSlice _ (z.val + t • P.coroot) = _
  rw [R.cartanSlice_add _ hh.1, ← mul_assoc]
  rfl

include hα hb in
set_option maxHeartbeats 850000 in
theorem eventually_regular_wallCartanPoint :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      R.IsRegular (g (P.splitWallChart (z,t)) : G) := by
  have hsplit := R.isSplitCartan_cartanSliceSubalgebra h hh.1
  obtain ⟨C⟩ := hsplit.nonempty_weightBasis
  obtain ⟨X,hX⟩ := C.exists_isRealRegular
  obtain ⟨B⟩ := hsplit.nonempty_sortedWeightBasis hX
  obtain ⟨r, hr, hreg⟩ := P.exists_regular_splitWallTube hh hb
    (P.wall_mem_maximalCompact hh hα hb ht) (R.zeroGroup_eq_top_of_isCompactCartan ht) B
  filter_upwards [Metric.ball_mem_nhds (0 : Z) hr] with z hball
  intro t ht'
  exact hreg (P.splitWallChart (z,t)) ⟨(z,t), ⟨hball,ht'⟩, rfl⟩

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

include hd hδ hχ hΘ μH in
set_option maxHeartbeats 1200000 in
/-- At exponent zero the two Levi contributions agree on the positive ray. -/
theorem inducedCharacter_wall (hR : R.IsConnectedRealPoints) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      (Real.sqrt |R.weylDiscriminant (rankOneRayPoint b P.coroot (z,t))| : ℂ) *
          Θ (g (P.splitWallChart (z,t))) = 2 * Q.normalizedZeroLeviCharacter Θδ (m z) := by
  filter_upwards [P.eventually_regular_wallCartanPoint hh hα hb ht] with z hz
  intro t ht'
  have he := P.inducedCartanCharacter_coroot hh ht Q hQ hR hd μM hδ hχ μ hΘ μH
    _ (hz t ht') (m z) t (P.commute_wallZeroLeviPoint hh hα hb ht Q hQ z)
    (P.wallCartanPoint_splitWallChart hh hα hb ht Q hQ z t)
  have hzero : ∀ X : Q.splitPart, (0 : Q.ComplexDual) X = 0 := fun _ => rfl
  simp only [hzero, Complex.exp_zero, one_add_one_eq_two, mul_comm _ (2 : ℂ)] at he
  exact he

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
  {χ₁ χ₂ : R.splitComponent →* ℂˣ} {δ₁ δ₂ : HilbertRepresentation.{v,w} G}
  {Θ₁ Θ₂ : G → ℂ}

include hd hδ hχ hΘ μH in
set_option maxHeartbeats 2400000 in
/-- Along the positive ray the comparison with the sum of adjacent limits is equivalent
at every height to a single character formula on the norm-one Levi. -/
theorem inducedCharacter_eq_adjacent_iff
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hΘ₁ : IsLocalRegularTraceDensity δ₁ χ₁ μ Θ₁) (hΘ₂ : IsLocalRegularTraceDensity δ₂ χ₂ μ Θ₂)
    (u : Z) (n : ℤ) (hx : R.exp ((T u + n • (Real.pi • N) : k) : R.lieAlgebra) = (b : G)) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      (Θ (g (P.splitWallChart (z,t))) =
        Θ₁ (rankOneRayPoint b P.coroot (z,t)) + Θ₂ (rankOneRayPoint b P.coroot (z,t)) ↔
      Q.normalizedZeroLeviCharacter Θδ (m z) =
        -((-1 : ℂ) ^ (q)) *
          ((-1 : ℂ) ^ (wallPairedRoots S β).card * wallResidualSign S β lam ^ n) *
            P.wallKernelSum hh ht S β lam (u + z)) := by
  have hi := P.inducedCharacter_wall hh hα hb ht Q hQ hd μM hδ hχ μ hΘ μH hR
  have hl := P.adjacentLimitWall_kernel hh hα hb hR hβ hn h₁ h₂ hΘ₁ hΘ₂ u n hx
  filter_upwards [hi, hl, P.eventually_regular_wallCartanPoint hh hα hb ht] with z hzi hzl hzr
  intro t ht'
  have hD : (Real.sqrt |R.weylDiscriminant (rankOneRayPoint b P.coroot (z,t))| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (hzr t ht'))).ne'
  rw [← mul_right_inj' hD, hzi t ht', hzl t ht']
  simp only [← mul_neg, mul_assoc, mul_right_inj' (show (2 : ℂ) ≠ 0 by norm_num)]

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
