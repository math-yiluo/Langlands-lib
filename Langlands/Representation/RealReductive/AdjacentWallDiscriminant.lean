import Langlands.Representation.RealReductive.AdjacentWallCompactSum
import Langlands.Representation.RealReductive.SplitWallPositivePhase

/-! # Discriminant normalization of adjacent limit traces -/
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

open private divide_wall wall_limit from
  Langlands.Representation.RealReductive.RealCartanRankOneRayDenominator
open private divide_last_coordinate from Langlands.Representation.RealReductive.CayleyQuadraticFactor

section Quadratic
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem derivative_norm_sq {A : Y × ℝ → ℂ} (ha : ContDiff ℝ ∞ A)
    {B : Y × ℝ → ℝ} (hb : Continuous B) {q : ℝ → ℝ} (hq : Continuous q) (hq0 : q 0 = 0)
    (he : ∀ p : Y × ℝ, ‖A p‖ ^ 2 = p.2 ^ 2 * |B (p.1, q p.2)|) :
    ‖rankOneWallDerivative A 0‖ ^ 2 = |B 0| := by
  have hz (y : Y) : A (y,0) = 0 := by simpa using he (y,0)
  obtain ⟨F,hF,hf,h₀⟩ := divide_wall ha hz
  rw [h₀]
  apply Complex.ofReal_injective
  refine wall_limit (F := fun p => (↑(‖F p‖ ^ 2) : ℂ)) (D := fun p => (↑|B p| : ℂ))
    (Complex.continuous_ofReal.comp (hF.continuous.norm.pow 2))
    (Complex.continuous_ofReal.comp hb.abs) hq hq0 (Eventually.of_forall fun p hp => ?_)
  apply congrArg Complex.ofReal
  apply mul_left_cancel₀ (pow_ne_zero 2 hp)
  simpa only [hf, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] using he p

/-- The two normal derivatives have the same norm when the squared norms
are absolute values of the same smooth function on opposite squares. -/
theorem norm_wallDerivative_eq_of_discriminant {A C : Y × ℝ → ℂ}
    (ha : ContDiff ℝ ∞ A) (hc : ContDiff ℝ ∞ C) (hz : ∀ y, A (y,0) = 0)
    {W : Y × ℝ → ℝ} (hw : ContDiff ℝ ∞ W)
    (he : ∀ p : Y × ℝ, ‖A p‖ ^ 2 = |W (p.1, p.2 ^ 2)|)
    (hf : ∀ p : Y × ℝ, ‖C p‖ ^ 2 = |W (p.1, -(p.2 ^ 2))|) :
    ‖rankOneWallDerivative A 0‖ = ‖rankOneWallDerivative C 0‖ := by
  obtain ⟨B,hB,h⟩ := divide_last_coordinate hw (fun y => by simpa [hz] using (he (y,0)).symm)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (derivative_norm_sq ha hB.continuous (continuous_id.pow 2) (by simp) (fun p => by
    rw [he, h, abs_mul, abs_of_nonneg (sq_nonneg _)]; rfl)).trans
    (derivative_norm_sq hc hB.continuous (continuous_id.pow 2).neg (by simp) (fun p => by
      rw [hf, h, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg _)]; rfl)).symm

end Quadratic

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

local notation "H" => R.cartanSliceSubalgebra h
local notation "k" => P.inverseCayleyCartan (And.left hh)
local notation "T" => P.inverseCayleyTangent (And.left hh)
local notation "q" => ((Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2)
variable {X : (R.cartanSliceSubalgebra h)} (B : SortedWeightBasis (R.cartanSliceSubalgebra h) X)
  (C : WeightBasis (R.cartanSliceSubalgebra h))
  {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)} {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}

include hα hb in
set_option maxHeartbeats 2300000 in
theorem norm_splitWallDerivative_eq_symmetric [ConnectedSpace G] (hR : R.IsConnectedRealPoints)
    (ht : R.IsCompactCartan k) (hS : R.IsPositiveSystem k (S : Set _))
    (x : k) (hx : R.exp (x : R.lieAlgebra) = (b : G)) :
    ‖rankOneWallDerivative (P.splitWallDenominator B b (C.rho X)) 0‖ =
      ‖P.symmetricWallDerivative hh S x‖ := by
  obtain ⟨Y,hY,hpos⟩ := hS
  obtain ⟨D⟩ := R.nonempty_compactCartanSliceBasis k ht Y hY
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan ht
  have hk : (b : G) ∈ R.maximalCompact := by
    rw [← hx]
    exact R.exp_mem_maximalCompact (ht.2 x.property)
  rw [← P.compactWallDerivative_eq_symmetric hh hα hb ht D hpos.symm x hx, norm_mul,
    Complex.norm_exp, R.rho_re_eq_zero (Δ := (S : Set _)) ht ⟨Y,hY,hpos⟩, Real.exp_zero, one_mul]
  obtain ⟨W,hW,he⟩ := P.exists_rankOneRayDiscriminant hh hα hb hR
  refine norm_wallDerivative_eq_of_discriminant
    (P.isRankOneRayDenominator_split hh h₀ B C b).1
    (P.isRankOneRayDenominator_compact hh hα hb h₀ D.basis D.toWeightBasis).1
    (P.splitWallDenominator_simple_zero B hh hα hb (C.rho X)).1 hW ?_ ?_
  · intro p
    rw [(he p).1, show P.splitWallDenominator B b (C.rho X) p =
      R.cartanSliceDenominator B C b (P.splitWallChart p) from
        cartanChamberDenominator_eq_slice B C b hh _, norm_cartanSliceDenominator B C hh h₀ hk,
      Real.sq_sqrt (abs_nonneg _)]
    rfl
  · intro p
    let b' := P.compactWallPoint hh hα hb
    have ht' := P.isThetaStableCartan_inverseCayleyCartan hh
    have hd : P.compactWallDenominator hh D.basis b
        (D.toWeightBasis.rho (R.cartanSliceChamber k Y)) p =
        R.cartanSliceDenominator D.basis D.toWeightBasis b' (P.compactWallChart hh p) :=
      cartanChamberDenominator_eq_slice D.basis D.toWeightBasis b' ht' _
    rw [(he p).2, hd, norm_cartanSliceDenominator D.basis D.toWeightBasis (b := b') ht' h₀ hk,
      Real.sq_sqrt (abs_nonneg _)]
    rfl

/-- The factor left by the Cayley normal rotation and the compact denominator. -/
def compactWallPhase (S : Finset (k →ₗ[ℝ] ℂ)) (x : k) : ℂ :=
  Complex.I * ‖P.symmetricWallDerivative hh S x‖ / P.symmetricWallDerivative hh S x

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]
variable {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
local notation "Δ₁" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) S : Finset _) : Set (k →ₗ[ℝ] ℂ))
variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup]
  [BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {χ₁ χ₂ : R.splitComponent →* ℂˣ} {δ₁ δ₂ : HilbertRepresentation.{v,w} G}
  {Θ₁ Θ₂ : G → ℂ}

include hα hb in
set_option maxHeartbeats 2600000 in
/-- The discriminant-normalized sum on the whole positive tube is independent
of the normal coordinate and expressed entirely on the compact side. -/
theorem adjacentLimitWall_discriminant [ConnectedSpace G] [T2Space G] [SecondCountableTopology G]
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hΘ₁ : IsLocalRegularTraceDensity δ₁ χ₁ μ Θ₁) (hΘ₂ : IsLocalRegularTraceDensity δ₂ χ₂ μ Θ₂)
    (x : k) (hx : R.exp (x : R.lieAlgebra) = (b : G)) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      (Real.sqrt |R.weylDiscriminant (rankOneRayPoint b P.coroot (z,t))| : ℂ) *
          (Θ₁ (rankOneRayPoint b P.coroot (z,t)) + Θ₂ (rankOneRayPoint b P.coroot (z,t))) =
        2 * P.compactWallPhase hh (insert β S) x *
          ((-1 : ℂ) ^ (q) * P.compactWallJumpSum hh h₁.1 Δ₁ Δ₂ lam (x + T z)) := by
  have hsplit := R.isSplitCartan_cartanSliceSubalgebra h hh.1
  let : Finite (rootReflectionGroup H) := hsplit.finite_rootReflectionGroup
  let : Fintype (rootReflectionGroup H) := Fintype.ofFinite _
  obtain ⟨C⟩ := hsplit.nonempty_weightBasis
  obtain ⟨X,hX⟩ := C.exists_isRealRegular
  obtain ⟨B⟩ := hsplit.nonempty_sortedWeightBasis hX
  let A := P.splitWallDenominator B b (C.rho X)
  have hd : rankOneWallDerivative A 0 ≠ 0 := (P.splitWallDenominator_simple_zero B hh hα hb _).2
  have hp : rankOneWallPhase A ≠ 0 := div_ne_zero hd
    (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hd))
  have hk : (b : G) ∈ R.maximalCompact := by
    rw [← hx]
    exact R.exp_mem_maximalCompact (h₁.1.2 x.property)
  have he := P.adjacentLimitWall_compact hh hα hb B C hR hβ hn h₁ h₂ hΘ₁ hΘ₂ hX x hx
  have hf := P.splitWallDenominator_eq_phase B C hh hα hb (R.zeroGroup_eq_top_of_isCompactCartan h₁.1) hk
  have hd' : rankOneWallPhase A * ‖P.symmetricWallDerivative hh (insert β S) x‖ =
      rankOneWallDerivative A 0 := by
    rw [← P.norm_splitWallDerivative_eq_symmetric hh hα hb B C hR h₁.1 h₁.2.2.1 x hx]
    exact rankOneWallPhase_mul_norm A
  filter_upwards [he,hf] with z hz hz'
  intro t ht
  apply mul_left_cancel₀ hp
  rw [← mul_assoc, ← hz' t ht, hz t ht, compactWallPhase, ← hd']
  ring

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
