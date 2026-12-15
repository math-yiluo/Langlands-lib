import Langlands.Representation.RealReductive.CompactResidualWeight
import Langlands.Representation.RealReductive.RealCartanRootReflection

/-! # Adjacent limit traces on the kernel of the distinguished root -/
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

include hα hb ht in
set_option maxHeartbeats 1300000 in
/-- A compact logarithm of the wall point has integral normal coordinate in units of π. -/
theorem exists_wallLogarithm : ∃ (u : Z) (n : ℤ),
    R.exp ((T u + n • (Real.pi • N) : k) : R.lieAlgebra) = (b : G) := by
  have hb' : (b : G) ∈ R.compactCartanSubgroup k := by
    apply R.mem_compactCartanSubgroup.mpr
    refine ⟨?_, R.mem_cartanSubgroup.mp (P.compactWallPoint hh hα hb).property⟩
    change (b : G) ∈ connectedComponent (1 : G)
    rw [PreconnectedSpace.connectedComponent_eq_univ]
    exact Set.mem_univ _
  obtain ⟨x,hx⟩ := compactCartanExponential R k ht ⟨b,hb'⟩
  obtain ⟨z,hz,r,he⟩ := (P.mem_inverseCayleyCartan hh.1 x).mp x.property
  obtain ⟨n,hn⟩ := Complex.exp_eq_one_iff.mp (P.exp_inverseCayleyRoot_eq_one hh hα hb x hx)
  rw [P.inverseCayleyRoot_apply hh.1 x z r he] at hn
  have hr : r = n * Real.pi := by
    have hi := congrArg Complex.im hn
    simp at hi
    linarith
  refine ⟨⟨z,hz⟩, n, ?_⟩
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul, ← hr,
    ← show x = T ⟨z,hz⟩ + r • N from Subtype.ext he]
  exact hx

set_option maxHeartbeats 1000000 in
omit [ConnectedSpace G] in
theorem exp_wallLogarithm (u : Z) (n : ℤ) :
    R.exp ((T u + n • (Real.pi • N) : k) : R.lieAlgebra) =
      R.exp (T u : R.lieAlgebra) * P.corootSign ^ n := by
  let E : Multiplicative k →* G := {
    toFun := fun x => R.exp (x.toAdd : R.lieAlgebra)
    map_one' := R.exp_zero
    map_mul' := fun x y => R.exp_add_of_commute (R.commute_of_mem_cartan
      (P.isCartanSubalgebra_inverseCayleyCartan hh.1) x.toAdd.property y.toAdd.property) }
  rw [P.corootSign_eq_exp]
  exact (map_mul E (Multiplicative.ofAdd (T u)) (Multiplicative.ofAdd (Real.pi • N) ^ n)).trans
    (congrArg (E (Multiplicative.ofAdd (T u)) * ·) (map_zpow E _ n))

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]

set_option maxHeartbeats 1600000 in
omit [ConnectedSpace G] in
theorem wallNormalFiber_kernel (hr : R.IsRoot k β) {j : J}
    (hj : j ∈ P.wallNormalFiber hh ht β) (z : Z) :
    β (discreteSeriesWeylInverse ht j (T z)) = 0 := by
  change discreteSeriesWeylRate ht β j (T z) = 0
  have hz : P.inverseCayleyRoot hh.1 (T z) = 0 := by
    rw [P.inverseCayleyRoot_apply hh.1 (T z) z.val 0 (by rw [zero_smul, add_zero]; rfl)]
    simp
  rcases P.weylRate_eq_inverseCayleyRoot_or_neg hh ht hr j (Finset.mem_filter.mp hj).2 with e|e <;>
    simp [e, hz]

/-- The normalized compact character terms on the common wall tangent. -/
def wallKernelSum (S : Finset (k →ₗ[ℝ] ℂ)) (β lam : k →ₗ[ℝ] ℂ) (z : Z) : ℂ :=
  ∑ j ∈ P.wallNormalFiber hh ht β,
    wallKernelTerm S β lam (discreteSeriesWeylInverse ht j (T z))

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup]
  [BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {χ₁ χ₂ : R.splitComponent →* ℂˣ} {δ₁ δ₂ : HilbertRepresentation.{v,w} G}
  {Θ₁ Θ₂ : G → ℂ}

include hα hb in
set_option maxHeartbeats 2600000 in
/-- The normalized trace sum as a compact Weyl sum on the root kernel. -/
theorem adjacentLimitWall_kernel [T2Space G] [SecondCountableTopology G]
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hΘ₁ : IsLocalRegularTraceDensity δ₁ χ₁ μ Θ₁) (hΘ₂ : IsLocalRegularTraceDensity δ₂ χ₂ μ Θ₂)
    (u : Z) (n : ℤ) (hx : R.exp ((T u + n • (Real.pi • N) : k) : R.lieAlgebra) = (b : G)) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      (Real.sqrt |R.weylDiscriminant (rankOneRayPoint b P.coroot (z,t))| : ℂ) *
          (Θ₁ (rankOneRayPoint b P.coroot (z,t)) + Θ₂ (rankOneRayPoint b P.coroot (z,t))) =
        -(2 * (-1 : ℂ) ^ (q)) *
          ((-1 : ℂ) ^ (wallPairedRoots S β).card * wallResidualSign S β lam ^ n) *
            P.wallKernelSum hh h₁.1 S β lam (u + z) := by
  let x := T u + n • (Real.pi • N)
  have he := P.adjacentLimitWall_residual hh hα hb hR hβ hn h₁ h₂ hΘ₁ hΘ₂ x hx
  have hf := P.eventually_wallResidual hh hα hb h₁.1 hR hβ h₁.2.2.1 x hx
  have hI := connectedRealPointsInnerType 𝔸 G R hR
  have hs := wallResidualSign_sq hI h₁.1 h₁.2.2.1 h₁.2.1
  have hr := IsPositiveSystem.isRoot R k h₁.2.2.1 (show β ∈ Δ₁ from Finset.mem_insert_self _ _)
  filter_upwards [he,hf] with z hz hz'
  intro t ht'
  rw [hz t ht', mul_assoc]
  congr 1
  rw [wallKernelSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hy := P.wallNormalFiber_kernel hh h₁.1 hr hj (u + z)
  have hterm := compactWallResidualTerm_eq_kernel hI h₁.1 hβ hn h₁.2.2.1 h₂.2.2.1 lam
    (x := discreteSeriesWeylInverse h₁.1 j (x + T z)) (y := discreteSeriesWeylInverse h₁.1 j (T (u + z)))
  have hsum : x + T z = T (u + z) + n • (Real.pi • N) := by
    rw [map_add]
    exact add_right_comm _ _ _
  rcases (Finset.mem_filter.mp hj).2 with e|e
  · refine hterm n hy ?_ (hz' j hj).1
    rw [hsum, map_add, map_zsmul, map_smul, e]
  · have hinv : (wallResidualSign S β lam)⁻¹ = wallResidualSign S β lam :=
      inv_eq_of_mul_eq_one_right (by rw [← sq, hs])
    rw [hterm (-n) hy _ (hz' j hj).1, zpow_neg, ← inv_zpow, hinv]
    rw [hsum, map_add, map_zsmul, map_smul, e, smul_neg, smul_neg, neg_smul]

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
