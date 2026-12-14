import Langlands.Representation.RealReductive.CartanChamberDenominatorSquare
import Langlands.Representation.RealReductive.SchmidCartanWallExpansion
import Langlands.Representation.RealReductive.SchmidCartanRayCharacter

/-! # The split character formula from the compact ray -/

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

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "𝓘R" => 𝓘(ℝ, R.lieAlgebra)
local notation "HC" => IsHarishChandraClass (G := G) 𝓘R
local notation "IsSplit(" a ")" => IsCompl (LinearMap.range (conjugationDifference 𝓘R a))
  (LinearMap.ker (conjugationDifference 𝓘R a))
variable [T2Space G]
namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α
local notation "a₀" => (b : G)

local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H
local notation "K" => R.cartanSliceSubalgebra (P.inverseCayleyCartan (And.left hh))

variable [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra h))]

/-- The alternating compact numerator with the normal variable on the
imaginary axis and arbitrary coefficients on the selected Weyl subset. -/
def compactRayNumerator (ν : H →ₗ[ℂ] ℂ) (weyl : Finset W) (sign : W → ℂ) (p : Z × ℝ) : ℂ :=
  ∑ w ∈ weyl, sign w * Complex.exp (wallOrbitWeight α ν w p.1 +
    Complex.I * (P.wallNormalRate ν w * p.2 : ℝ))

omit [T2Space G] in
private theorem compactRayNumerator_eq [inst : DecidableEq W] (ν : H →ₗ[ℂ] ℂ) (weyl : Finset W) (sign : W → ℂ)
    (p : Z × ℝ) :
    P.compactRayNumerator ν weyl sign p = Complex.I *
      schmidCartanRaySum (P.wallNormalRate ν) (wallOrbitWeight α ν)
        (fun w => if w ∈ weyl then sign w else 0) Complex.I p := by
  rw [schmidCartanRaySum, Finset.mul_sum]
  simp only [← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero, one_mul, ite_mul, zero_mul,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, compactRayNumerator]

set_option maxHeartbeats 3200000 in
include hα hb in
/-- The compact formula and the regular central equations give the Schmid
numerator throughout a positive split tube, with the relative factor of
the two chamber denominators. -/
theorem eventually_splitWall_eq_of_compactRay
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hc : HC) (ha : IsSplit(a₀)) (μ : Measure G) [μ.IsHaarMeasure]
    {D : ManifoldTestFunction 𝓘R G →ₗ[ℂ] ℂ} {ev : ℂ}
    (hD : IsHarishChandraCasimirEigenDistribution 𝓘R hc D ev)
    {θ : G → ℂ} (hθ : IsSmoothHaarRepresentativeOn 𝓘R μ D {g | IsHarishChandraRegular 𝓘R g} θ)
    (hclass : ∀ x y, IsConj x y → θ x = θ y)
    (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤) (hk : (b : G) ∈ R.maximalCompact)
    {X : H} (B : SortedWeightBasis H X) (hX : IsRealRegular H X) (C : WeightBasis H)
    {Y : K} (B' : SortedWeightBasis K Y) (C' : WeightBasis K)
    (ν : H →ₗ[ℂ] ℂ) (hν : Function.Injective fun w : W => w.val ν)
    (hr : ∀ i : ReflectionRoot H, (ν i.coroot).im = 0)
    (hgerm : HasRegularEigenfunctionGerms θ
      (highestWeightVermaCentralCharacter (R.isSplitCartan_cartanSliceSubalgebra h hh.1)
        hX (ν - C.rho X)))
    {E : Type*} (weyl : Finset W) (positive : Finset E) (root : W → E) (sign : W → ℂ)
    (hside : ∀ w ∈ weyl, root w ∈ positive ↔ P.wallNormalRate ν w < 0)
    (hcompact : HasRayCharacterFormula b P.compactDirection θ
      (P.compactWallDenominator hh B' b (C'.rho Y)) (P.compactRayNumerator ν weyl sign))
    {L d : ℝ} (hL : 0 ≤ L) (hbound : ∀ g, R.IsRegular g →
      Real.sqrt |R.weylDiscriminant g| * ‖θ g‖ ≤ L * (1 + R.cartanLength g) ^ d) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      P.splitWallDenominator B b (C.rho X) (z,t) * θ (rankOneRayPoint b P.coroot (z,t)) =
        (Complex.I * rankOneWallDerivative (P.splitWallDenominator B b (C.rho X)) 0 /
          rankOneWallDerivative (P.compactWallDenominator hh B' b (C'.rho Y)) 0) *
        schmidSplitCartanNumerator weyl positive root sign
          (fun w => wallOrbitWeight α ν w z + (P.wallNormalRate ν w * t : ℝ))
          (fun w => wallOrbitWeight α ν (P.wallPartner hα w) z +
            (P.wallNormalRate ν (P.wallPartner hα w) * t : ℝ)) := by
  obtain ⟨c,hc'⟩ := P.exists_splitWallRaySum hh hα hb ν hR h₀ hk B hX C θ hν hr hgerm
  let A := P.splitWallDenominator B b (C.rho X)
  let F := schmidCartanRaySum (P.wallNormalRate ν) (wallOrbitWeight α ν) c 1
  have hall : ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      A (z,t) * θ (rankOneRayPoint b P.coroot (z,t)) = F (z,t) := by
    simpa only [A, F, schmidCartanRaySum, inv_one, one_mul, schmidSplitCartanExpansion] using hc'
  have h₁ : HasRayCharacterFormula b P.coroot θ A F := by
    have ht : Tendsto (@Prod.fst Z ℝ) (𝓝 0) (𝓝 0) := continuous_fst.tendsto 0
    filter_upwards [ht.eventually hall] with p hp
    exact hp p.2
  have hfar : ∀ᶠ z : Z in 𝓝 0, ∀ᶠ t : ℝ in atTop,
      A (z,t) * θ (rankOneRayPoint b P.coroot (z,t)) = F (z,t) := by
    filter_upwards [hall] with z hz
    exact (eventually_gt_atTop 0).mono hz
  have h₂ := hcompact
  rw [show P.compactRayNumerator ν weyl sign = _ from funext (P.compactRayNumerator_eq (inst := Classical.typeDecidableEq _) ν weyl sign)] at h₂
  obtain ⟨hz,hd⟩ := P.splitWallDenominator_simple_zero B hh hα hb (C.rho X)
  filter_upwards [hc'] with z hcz
  intro t ht
  rw [hcz t ht]
  exact P.schmidSplitCartanExpansion_eq_numerator_of_rayCharacter hh hα hb hc ha μ hD hθ hclass
    (P.wallNormalRate ν) (wallOrbitWeight α ν) weyl positive root sign
    (P.wallPartner hα) (P.wallPartner_involutive hα) c (P.wallNormalRate_partner hα ν)
    (P.wallNormalRate_ne_zero hh hα ν hr hν) hside (P.wallOrbitWeight_eq_iff hα ν hh hν)
    hR Complex.I_ne_zero (P.isRankOneRayDenominator_split hh h₀ B C b)
    (P.isRankOneRayDenominator_compact hh hα hb h₀ B' C') hz hd h₁ h₂ hfar hL hbound z t

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
