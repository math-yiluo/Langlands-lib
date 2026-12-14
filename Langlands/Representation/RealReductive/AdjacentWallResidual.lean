import Langlands.Representation.RealReductive.CompactWallRootPeriod

/-! # Compact residual formula for adjacent limit traces -/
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

section Residual

variable {t : LieSubalgebra ℝ R.lieAlgebra} {S : Finset (t →ₗ[ℝ] ℂ)} {β : t →ₗ[ℝ] ℂ}
local notation "Δ" => ((insert β S : Finset _) : Set (t →ₗ[ℝ] ℂ))

/-- The factor contributed by the residual denominator and the parameter. -/
def compactWallResidualTerm (S : Finset (t →ₗ[ℝ] ℂ)) (β lam : t →ₗ[ℝ] ℂ) (x : t) : ℂ :=
  (‖compactWallResidualDenominator S β x‖ : ℂ) / compactWallResidualDenominator S β x *
    Complex.exp (lam x)

private theorem conjugate_residual (ht : R.IsCompactCartan t) (hΔ : R.IsPositiveSystem t Δ)
    (hs : β ∉ S) (x : t) (hx : Complex.exp (β x) = 1) :
    starRingEnd ℂ (compactWallResidualDenominator S β x) =
      (-1 : ℂ) ^ S.card * compactWallResidualDenominator S β x := by
  have hroot (γ : t →ₗ[ℝ] ℂ) (hγ : γ ∈ S) : (γ x).re = 0 :=
    (compactCartanRootNegation R t ht γ (IsPositiveSystem.isRoot R t hΔ (Finset.mem_insert_of_mem hγ))).1 x
  have hc (z : ℂ) (hz : z.re = 0) : starRingEnd ℂ z = -z := by
    apply Complex.ext <;> simp [hz]
  have he : starRingEnd ℂ (∏ γ ∈ S, (1 - Complex.exp (-(γ x)))) =
      (-1 : ℂ) ^ S.card * ((∏ γ ∈ S, Complex.exp (γ x)) *
        ∏ γ ∈ S, (1 - Complex.exp (-(γ x)))) := by
    rw [map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_neg]
    refine Finset.prod_congr rfl fun γ hγ => ?_
    rw [map_sub, map_one, ← Complex.exp_conj, map_neg, hc _ (hroot γ hγ), neg_neg,
      Complex.exp_neg, mul_sub, mul_one, mul_inv_cancel₀ (Complex.exp_ne_zero _), neg_sub]
  have hr : ∏ γ ∈ S, Complex.exp (γ x) = Complex.exp (rho Δ x + rho Δ x) := by
    have e := congrArg (fun a : t →ₗ[ℝ] ℂ => a x) (R.sum_positiveRootsFinset_eq_two_rho ht hΔ)
    have hp : R.positiveRootsFinset ht hΔ = insert β S := by
      ext γ
      exact R.mem_positiveRootsFinset ht hΔ
    rw [hp, two_nsmul, LinearMap.add_apply, LinearMap.sum_apply, Finset.sum_insert hs] at e
    rw [← e, Complex.exp_add, hx, one_mul, Complex.exp_sum]
  unfold compactWallResidualDenominator
  rw [map_mul, ← Complex.exp_conj, hc _ (R.rho_re_eq_zero ht hΔ x), he, hr,
    mul_left_comm _ ((-1 : ℂ) ^ S.card), ← mul_assoc (Complex.exp _), ← Complex.exp_add,
    neg_add_cancel_left]

private theorem phase_eventually {E : Type*} [TopologicalSpace E] {a : E} {D : E → ℂ}
    (hD : ContinuousAt D a) (hn : D a ≠ 0) {c : ℂ} (he : ∀ z, starRingEnd ℂ (D z) = c * D z) :
    ∀ᶠ z in 𝓝 a, D z ≠ 0 ∧ (‖D z‖ : ℂ) / D z = (‖D a‖ : ℂ) / D a := by
  let p (z : E) := (‖D z‖ : ℂ) / D z
  have hp : ContinuousAt p a := (Complex.continuous_ofReal.continuousAt.comp hD.norm).div hD hn
  have hp' : p a ≠ 0 := div_ne_zero (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hn)) hn
  have hs (z : E) (hz : D z ≠ 0) : p z ^ 2 = c := by
    unfold p
    rw [div_pow, ← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, he,
      mul_left_comm, ← sq, mul_div_cancel_right₀ _ (pow_ne_zero 2 hz)]
  have hne : p a ≠ -p a := fun e => mul_ne_zero (two_ne_zero : (2 : ℂ) ≠ 0) hp'
    (by rw [two_mul, ← sub_neg_eq_add, ← e, sub_self])
  filter_upwards [hD.eventually_ne hn, hp.eventually_ne hne] with z hz hz'
  exact ⟨hz, (sq_eq_sq_iff_eq_or_eq_neg.mp ((hs z hz).trans (hs a hn).symm)).resolve_right hz'⟩

end Residual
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
variable {S : Finset ((P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ)} {β : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
local notation "N" => P.inverseCayleyNormal (And.left hh)
local notation "J" => R.compactWeylGroup k
variable [ConnectedSpace G] (ht : R.IsCompactCartan (P.inverseCayleyCartan hh.1))
variable {lam : (P.inverseCayleyCartan hh.1) →ₗ[ℝ] ℂ}
local notation "Δ₁" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) S : Finset _) : Set (k →ₗ[ℝ] ℂ))

include hα hb in
set_option maxHeartbeats 1600000 in
theorem compactWallPhase_ne_zero (hR : R.IsConnectedRealPoints)
    (hS : R.IsPositiveSystem k (S : Set _)) (x : k) (hx : R.exp (x : R.lieAlgebra) = (b : G))
    (hc : R.IsCompactCartan k) : P.compactWallPhase hh S x ≠ 0 := by
  have hsplit := R.isSplitCartan_cartanSliceSubalgebra h hh.1
  obtain ⟨C⟩ := hsplit.nonempty_weightBasis
  obtain ⟨X,hX⟩ := C.exists_isRealRegular
  obtain ⟨B⟩ := hsplit.nonempty_sortedWeightBasis hX
  have hd : ‖P.symmetricWallDerivative hh S x‖ ≠ 0 := by
    rw [← P.norm_splitWallDerivative_eq_symmetric hh hα hb B C hR hc hS x hx]
    exact norm_ne_zero_iff.mpr (P.splitWallDenominator_simple_zero B hh hα hb _).2
  exact div_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hd))
    (norm_ne_zero_iff.mp hd)

/-- The compact Weyl elements carrying the wall normal back to either generator. -/
def wallNormalFiber [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]
    (β : k →ₗ[ℝ] ℂ) : Finset J :=
  Finset.univ.filter fun j => discreteSeriesWeylInverse ht j N = R.compactCartanCorootGenerator β ∨
    discreteSeriesWeylInverse ht j N = -R.compactCartanCorootGenerator β

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hh.1))]

include hα hb in
set_option maxHeartbeats 2200000 in
theorem eventually_wallResidual (hR : R.IsConnectedRealPoints)
    (hs : β ∉ S) (hA : R.IsPositiveSystem k Δ₁) (x : k) (hx : R.exp (x : R.lieAlgebra) = (b : G)) :
    ∀ᶠ z : Z in 𝓝 0, ∀ j ∈ P.wallNormalFiber hh ht β,
      let y := discreteSeriesWeylInverse ht j (x + T z)
      compactWallResidualDenominator S β y ≠ 0 ∧
        (‖compactWallResidualDenominator S β y‖ : ℂ) / compactWallResidualDenominator S β y =
          compactDirectionalPhase (insert β S) (discreteSeriesWeylInverse ht j x)
            (R.compactCartanCorootGenerator β) := by
  have hβ := IsPositiveSystem.isRoot R k hA (show β ∈ Δ₁ from Finset.mem_insert_self _ _)
  have hp := P.compactWallPhase_ne_zero hh hα hb hR hA x hx ht
  rw [P.compactWallPhase_eq_directional] at hp
  apply (eventually_all_finset _).mpr
  intro j hj
  have hj' := (Finset.mem_filter.mp hj).2
  let E := discreteSeriesWeylInverse ht j
  let D (z : Z) := compactWallResidualDenominator S β (E (x + T z))
  have he (z : Z) := P.exp_root_weylInverse_eq_one hh hα hb ht hβ x hx j hj' z
  have hz : (‖D 0‖ : ℂ) / D 0 = compactDirectionalPhase (insert β S) (E x)
      (R.compactCartanCorootGenerator β) := by
    have e := he 0
    rw [map_zero, add_zero] at e
    simpa only [D, map_zero, add_zero] using (compactDirectionalPhase_eq_residual ht hβ hs _ e).symm
  have hn : D 0 ≠ 0 := by
    have hd : discreteSeriesWeylDet ht j ≠ 0 := norm_ne_zero_iff.mp (by
      rw [(symmetricDenominator_weyl ht hA j).1]; exact one_ne_zero)
    have hne := mul_ne_zero hd hp
    rw [← compactDirectionalPhase_weyl ht hA] at hne
    intro h
    rw [h, div_zero] at hz
    rcases hj' with hj | hj
    · rw [hj] at hne
      exact hne hz.symm
    · rw [hj, compactDirectionalPhase_neg] at hne
      exact hne (neg_eq_zero.mpr hz.symm)
  have hD : ContinuousAt D 0 := by
    have hv : Continuous (fun z : Z => E (x + T z)) :=
      E.toLinearEquiv.toContinuousLinearEquiv.continuous.comp
        (continuous_const.add ((T).continuous_of_finiteDimensional))
    have ha (a : k →ₗ[ℝ] ℂ) : Continuous (fun z : Z => a (E (x + T z))) :=
      a.continuous_of_finiteDimensional.comp hv
    unfold D compactWallResidualDenominator
    apply Continuous.continuousAt
    exact (ha _).cexp.mul (continuous_finsetProd _ fun γ _ => continuous_const.sub (ha γ).neg.cexp)
  exact (phase_eventually hD hn (fun z => conjugate_residual ht hA hs _ (he z))).mono
    fun z h => ⟨h.1, h.2.trans hz⟩
variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup]
  [BorelSpace R.zeroGroup] {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {χ₁ χ₂ : R.splitComponent →* ℂˣ} {δ₁ δ₂ : HilbertRepresentation.{v,w} G}
  {Θ₁ Θ₂ : G → ℂ}

include hα hb in
set_option maxHeartbeats 2600000 in
/-- The normalized trace sum as a compact Weyl sum with one root factor removed. -/
theorem adjacentLimitWall_residual [T2Space G] [SecondCountableTopology G]
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hΘ₁ : IsLocalRegularTraceDensity δ₁ χ₁ μ Θ₁) (hΘ₂ : IsLocalRegularTraceDensity δ₂ χ₂ μ Θ₂)
    (x : k) (hx : R.exp (x : R.lieAlgebra) = (b : G)) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      (Real.sqrt |R.weylDiscriminant (rankOneRayPoint b P.coroot (z,t))| : ℂ) *
          (Θ₁ (rankOneRayPoint b P.coroot (z,t)) + Θ₂ (rankOneRayPoint b P.coroot (z,t))) =
        -(2 * (-1 : ℂ) ^ (q)) * ∑ j ∈ P.wallNormalFiber hh h₁.1 β,
          compactWallResidualTerm S β lam (discreteSeriesWeylInverse h₁.1 j (x + T z)) := by
  have he := P.adjacentLimitWall_discriminant hh hα hb hR hβ hn h₁ h₂ hΘ₁ hΘ₂ x hx
  have hf := P.eventually_wallResidual hh hα hb h₁.1 hR hβ h₁.2.2.1 x hx
  filter_upwards [he,hf] with z hz hz'
  intro t ht'
  rw [hz t ht', mul_assoc, mul_left_comm (P.compactWallPhase hh _ x),
    P.compactWallPhase_mul_jumpSum hh hα h₁.1 h₁.2.2.1 h₂.2.2.1, mul_neg, mul_neg,
    neg_mul, mul_assoc]
  congr 3
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold compactWallResidualTerm
  rw [(hz' j hj).2]

end RealCartanRootTriple
end RealReductiveGroup
end Langlands.RealReductive
