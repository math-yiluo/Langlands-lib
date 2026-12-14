import Langlands.Representation.RealReductive.SchmidCartanCayleyExpansion
import Langlands.Representation.RealReductive.RealCartanCasimirMatching

/-! # Transfer of the compact coefficients to the negative split rates -/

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

section Pairing
variable {J : Type*} [Fintype J]

/-- Keep the difference of the compact coefficients on each reflected
pair at its negative normal rate. -/
def negativeWallSum (r : J → ℝ) (s : Equiv.Perm J) (c f : J → ℂ) : ℂ :=
  ∑ j ∈ Finset.univ.filter (fun j => r j < 0), (c j - c (s j)) * Complex.exp (f j)

theorem schmidSplitCartanNumerator_eq_negativeWallSum (r : J → ℝ)
    (s : Equiv.Perm J) (hs : Function.Involutive s) (hr : ∀ j, r (s j) = -r j)
    (hn : ∀ j, r j ≠ 0) (c f : J → ℂ) :
    schmidSplitCartanNumerator Finset.univ (Finset.univ.filter (fun j => r j < 0))
      id c f (fun j => f (s j)) = negativeWallSum r s c f := by
  let g (j : J) := if r j < 0 then c (s j) * Complex.exp (f j) else 0
  let a (j : J) := if r j < 0 then c j * Complex.exp (f j) else 0
  have he : schmidSplitCartanNumerator Finset.univ (Finset.univ.filter (fun j => r j < 0))
      id c f (fun j => f (s j)) = ∑ j, (a j - g (s j)) := by
    apply Finset.sum_congr rfl
    intro j _
    rcases lt_or_gt_of_ne (hn j) with h | h
    · simp [a,g,hr,h,not_lt.mpr h.le]
    · simp [a,g,hr,hs j,h,not_lt.mpr h.le]
  rw [he, Finset.sum_sub_distrib, Equiv.sum_comp s g, negativeWallSum]
  simp only [a,g,← Finset.sum_filter, sub_mul, Finset.sum_sub_distrib]

end Pairing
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
variable [T2Space G]
namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α

local notation "H" => R.cartanSliceSubalgebra h
local notation "W" => rootReflectionGroup H
local notation "K" => R.cartanSliceSubalgebra (P.inverseCayleyCartan (And.left hh))

variable [Fintype (rootReflectionGroup (R.cartanSliceSubalgebra h))]
  (Λ : h →ₗ[ℝ] ℂ)
local notation "ν" => R.cartanSliceForm h Λ
local notation "rate" => P.wallNormalRate ν
local notation "partner" => P.wallPartner hα

set_option maxHeartbeats 3200000 in
include hα hb in
/-- A common Weyl indexing for the compact and split expansions. At each
negative rate the split coefficient is a common factor times the difference
of the two corresponding compact coefficients. -/
theorem exists_matchedWallCoefficients
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hc : HC) (μ : Measure G) [μ.IsHaarMeasure]
    {D : ManifoldTestFunction 𝓘R G →ₗ[ℂ] ℂ} {ev : ℂ}
    (hD : IsHarishChandraCasimirEigenDistribution 𝓘R hc D ev)
    {θ : G → ℂ} (hθ : IsSmoothHaarRepresentativeOn 𝓘R μ D {g | IsHarishChandraRegular 𝓘R g} θ)
    (hclass : ∀ x y, IsConj x y → θ x = θ y)
    (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤) (hk : (b : G) ∈ R.maximalCompact)
    {X : H} (B : SortedWeightBasis H X) (hX : IsRealRegular H X) (C : WeightBasis H)
    {Y : K} (B' : SortedWeightBasis K Y) (hY : IsRealRegular K Y) (C' : WeightBasis K)
    (hν : IsRealCorootRegular ν) (hg : HasRegularEigenfunctionGerms θ
      (R.expChartCentralCharacter (R.cartanSliceParameterCharacter hh.1 ν)))
    {L d : ℝ} (hL : 0 ≤ L) (hbound : ∀ g, R.IsRegular g →
      Real.sqrt |R.weylDiscriminant g| * ‖θ g‖ ≤ L * (1 + R.cartanLength g) ^ d) :
    ∃ c : W → ℂ, HasRayCharacterFormula b P.compactDirection θ
      (P.compactWallDenominator hh B' b (C'.rho Y)) (P.compactRayNumerator ν Finset.univ c) ∧
      ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
        P.splitWallDenominator B b (C.rho X) (z,t) * θ (rankOneRayPoint b P.coroot (z,t)) =
          (Complex.I * rankOneWallDerivative (P.splitWallDenominator B b (C.rho X)) 0 /
            rankOneWallDerivative (P.compactWallDenominator hh B' b (C'.rho Y)) 0) *
          negativeWallSum rate partner c (fun w => wallOrbitWeight α ν w z + (rate w * t : ℝ)) := by
  have hi := hν.injective (R.isSplitCartan_cartanSliceSubalgebra h hh.1)
  have hr (i : ReflectionRoot H) : (ν i.coroot).im = 0 := by
    obtain ⟨x,y,hx,hy,hxy⟩ := i.bracket
    obtain ⟨r,_,he⟩ := hν _ _ ⟨x,y,hx,hy,hxy,i.two⟩
    rw [he,Complex.ofReal_im]
  obtain ⟨c,hc'⟩ := P.exists_compactRayNumerator hh hα hb Λ hR h₀ B' hY C' θ hi hr hg
  refine ⟨c,hc',?_⟩
  rw [expChartCentralCharacter_parameter h hh.1 hX C] at hg
  have hmatch := P.eventually_splitWall_eq_of_compactRay hh hα hb hc
    (isCompl_conjugationDifference_cartan hh B b) μ hD hθ hclass hR h₀ hk B hX C B' C'
    ν hi hr hg Finset.univ (Finset.univ.filter (fun w => rate w < 0)) id c
    (fun w _ => by simp) hc' hL hbound
  filter_upwards [hmatch] with z hz
  intro t ht
  exact (hz t ht).trans (congrArg (fun x : ℂ => _ * x)
    (schmidSplitCartanNumerator_eq_negativeWallSum rate partner (P.wallPartner_involutive hα)
      (P.wallNormalRate_partner hα ν) (P.wallNormalRate_ne_zero hh hα ν hr hi) c
      (fun w => wallOrbitWeight α ν w z + (rate w * t : ℝ))))

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
