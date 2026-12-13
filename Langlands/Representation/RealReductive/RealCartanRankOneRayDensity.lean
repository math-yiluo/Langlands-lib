import Langlands.Representation.RealReductive.RealCartanRankOneGroupMatching
import Langlands.Analysis.LocalSmoothCutoff

/-! # A common smooth factor on the two rank-one Cartan rays -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Langlands.Analysis
open Filter TopologicalSpace MeasureTheory Set
open scoped ContDiff Distributions Manifold Topology
open Langlands.Archimedean Langlands.Geometry.Manifold Langlands.HarmonicAnalysis
  Langlands.LinearLieGroup

namespace Langlands.RealReductive.RealReductiveGroup
section Derivative

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private def rayMul (m : Y × ℝ → ℝ) (s : ℝ) (F : Y × ℝ → ℂ) (p : Y × ℝ) :=
  (m (p.1, s * p.2 ^ 2) : ℂ) * F p

private theorem contDiff_rayMul {m : Y × ℝ → ℝ} (hm : ContDiff ℝ ∞ m)
    (s : ℝ) {F : Y × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) : ContDiff ℝ ∞ (rayMul m s F) := by
  have ht : ContDiff ℝ ∞ (fun p : Y × ℝ => p.2) := contDiff_snd
  have hs : ContDiff ℝ ∞ (fun _ : Y × ℝ => s) := contDiff_const
  have hq : ContDiff ℝ ∞ (fun p : Y × ℝ => s * p.2 ^ 2) := by
    simp only [sq]
    exact hs.mul (ht.mul ht)
  exact (Complex.ofRealCLM.contDiff.comp (hm.comp (contDiff_fst.prodMk hq))).mul hF

private theorem derivative_rayMul {m : Y × ℝ → ℝ} (hm : ContDiff ℝ ∞ m)
    (s : ℝ) {F : Y × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (z : Y) :
    rankOneWallDerivative (rayMul m s F) z = m (z,0) • rankOneWallDerivative F z := by
  have hq : HasDerivAt (fun t : ℝ => s * t ^ 2) 0 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).pow 2).const_mul s
  have hm' : HasDerivAt (fun t : ℝ => m (z, s * t ^ 2)) 0 0 := by
    simpa [show ((0 : Y), (0 : ℝ)) = 0 by rfl] using! ((hm.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const _ z).prodMk hq))
  have hf : DifferentiableAt ℝ (fun t : ℝ => F (z,t)) 0 :=
    (hF.differentiable (by simp) _).comp 0 (show DifferentiableAt ℝ (fun t : ℝ => (z,t)) 0 by fun_prop)
  simpa [rayMul, rankOneWallDerivative, Complex.real_smul] using! (hm'.ofReal_comp.mul hf.hasDerivAt).deriv

end Derivative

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

private abbrev fixedTangentModule (a : G) : Submodule ℝ R.lieAlgebra :=
  (realAdjointFixedSubalgebra 𝓘R a).toSubmodule

local notation "K(" a ")" => fixedTangentModule (R := R) a
variable [T2Space G]
local notation "Params(" a ")" => (LinearMap.range (conjugationDifference 𝓘R a)) × K(a)
namespace RealCartanRootTriple

variable {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α
local notation "Coord(" hc "," ha ")" => (P.rankOneExponentialSliceCoordinates hh hα hb hc ha)
local notation "a₀" => (b : G)

/-- A section of the quadratic invariant in the positive first-root patch. -/
def rankOneWallSection (u q : ℝ) : Fin 3 → ℝ := ![u, q / u, 0]

private theorem contDiff_rankOneWallSection (u : ℝ) : ContDiff ℝ ∞ (rankOneWallSection u) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i <;> simp [rankOneWallSection] <;> fun_prop

set_option synthInstance.maxHeartbeats 130000 in
set_option maxHeartbeats 2600000 in
/-- On the two punctured Cartan rays the half-density is a single smooth
germ in the central coordinates and the signed quadratic invariant. -/
theorem exists_rankOneCartanRayHalfDensity (hc : HC) (ha : IsSplit(a₀))
    (L : Params(a₀) ≃L[ℝ] R.lieAlgebra) :
    ∃ m : Z × ℝ → ℝ, ContDiff ℝ ∞ m ∧ 0 < m 0 ∧
      ∀ᶠ p in 𝓝 (0 : Z × ℝ), p.2 ≠ 0 →
        fixedExponentialSliceHalfDensity 𝓘R a₀ L (Coord(hc, ha) (p.1, rankOneCartanRay p.2)) = m p := by
  let A := Coord(hc, ha)
  obtain ⟨e, h₀, he⟩ := isLocalDiffeomorphAt_fixedExponentialConjugationSlice 𝓘R a₀ ha
  have hloc := isLocalDiffeomorphOn_of_eqOn_openPartialHomeomorph 𝓘R e.toOpenPartialHomeomorph
    e.contMDiffOn_toFun e.contMDiffOn_invFun he
  let ρ := fixedExponentialSliceDensity 𝓘R a₀ L
  have hρ : ContDiffOn ℝ ∞ ρ e.source := contDiffOn_rightCoordinateDensity 𝓘R L
    (contMDiff_fixedExponentialConjugationSlice 𝓘R a₀) hloc
  have hpos (p : Params(a₀)) (hp : p ∈ e.source) : 0 < ρ p :=
    rightCoordinateDensity_pos 𝓘R L (hloc ⟨p,hp⟩)
  let σ (u : ℝ) (p : Z × ℝ) : Params(a₀) := (0, A (p.1, rankOneWallSection u p.2))
  have hs : Continuous (fun u => σ u 0) := by
    have heq : (fun u => σ u 0) = fun u => (0, A (0, u • ![1, 0, 0])) := by
      funext u
      change (0, A (0, rankOneWallSection u 0)) = _
      have ht : rankOneWallSection u 0 = u • ![1, 0, 0] := by
        funext i; fin_cases i <;> simp [rankOneWallSection]
      rw [ht]
    rw [heq]
    fun_prop
  have hz : σ 0 0 = 0 := by
    have ht : rankOneWallSection 0 0 = 0 := by funext i; fin_cases i <;> simp [rankOneWallSection]
    change (0, A (0, rankOneWallSection 0 0)) = (0, 0)
    rw [ht, show ((0 : Z), (0 : Fin 3 → ℝ)) = 0 from rfl, map_zero]
  obtain ⟨u, hu, hu₀⟩ := ((show ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 < u from self_mem_nhdsWithin).and
    ((hs.continuousAt.eventually (e.open_source.mem_nhds (show σ 0 0 ∈ e.source by rw [hz]; exact h₀))).filter_mono
      nhdsWithin_le_nhds)).exists
  have hσ : ContDiff ℝ ∞ (σ u) := contDiff_const.prodMk (A.contDiff.comp
    (contDiff_fst.prodMk ((contDiff_rankOneWallSection u).comp contDiff_snd)))
  let Ω := σ u ⁻¹' e.source
  have ho : IsOpen Ω := e.open_source.preimage hσ.continuous
  let v (p : Z × ℝ) := Real.sqrt (ρ (σ u p))
  have hv : ContDiffOn ℝ ∞ v Ω := (hρ.sqrt fun y hy => (hpos y hy).ne').comp
    hσ.contDiffOn (mapsTo_preimage _ _)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (show (0 : Z × ℝ) ∈ Ω from hu₀))
  obtain ⟨a, _, ha₁, _, hm⟩ := exists_contDiff_cutoff_smul ho (isCompact_closedBall _ _) hball hv
  refine ⟨_, hm, ?_, ?_⟩
  · rw [ha₁ (Metric.mem_closedBall_self hr.le), Pi.one_apply, one_smul]
    exact Real.sqrt_pos.mpr (hpos _ hu₀)
  filter_upwards [Metric.closedBall_mem_nhds (0 : Z × ℝ) hr] with p hp
  intro hq
  rw [ha₁ hp, Pi.one_apply, one_smul]
  let x := rankOneWallSection u p.2
  have hx : x 0 * x 1 + x 2 ^ 2 = p.2 := by
    change u * (p.2 / u) + (0 : ℝ) ^ 2 = _
    field_simp
    ring
  have h := P.weightedSliceValue_eq_cartanRay hh hα hb hc ha L
    (θ := fun _ => 1) (fun _ _ _ => rfl) p.1 x hu (hx.trans_ne hq)
  rw [hx] at h
  simp only [weightedSliceValue, Complex.real_smul, mul_one, Complex.ofReal_inj] at h
  exact h.symm

/-- The unweighted group character times the ray parameter on the two
punctured rays, with smooth extensions supplied separately. -/
def HasCartanRayNumerators (b : R.cartanSubgroup h) (θ : G → ℂ) (F N : Z × ℝ → ℂ) : Prop :=
  ∀ᶠ p in 𝓝 (0 : Z × ℝ), p.2 ≠ 0 →
    Real.sqrt |p.2| • θ ((b : G) * R.exp ((p.1.val : R.lieAlgebra) +
      rankOneNormalVector (R := R) P.coroot P.positive (R.daggerLie P.positive) p.2)) =
      (if 0 < p.2 then F else N) (p.1, Real.sqrt |p.2|)


set_option maxHeartbeats 2600000 in
include hh hα hb in
/-- The first normal derivatives of the unweighted numerators coincide on a
wall neighborhood. No chart normalization enters the ray hypothesis. -/
theorem eventually_rankOneWallDerivative_eq_of_casimir
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hc : HC) (ha : IsSplit(a₀)) (μ : Measure G) [μ.IsHaarMeasure]
    {D : ManifoldTestFunction 𝓘R G →ₗ[ℂ] ℂ} {ev : ℂ}
    (hD : IsHarishChandraCasimirEigenDistribution 𝓘R hc D ev)
    {θ : G → ℂ} (hθ : IsSmoothHaarRepresentativeOn 𝓘R μ D {g | IsHarishChandraRegular 𝓘R g} θ)
    (hclass : ∀ x y, IsConj x y → θ x = θ y)
    {F N : Z × ℝ → ℂ} (hF : ContDiff ℝ ∞ F) (hN : ContDiff ℝ ∞ N)
    (hray : P.HasCartanRayNumerators b θ F N) :
    ∀ᶠ z in 𝓝 (0 : Z), rankOneWallDerivative F z = rankOneWallDerivative N z := by
  obtain ⟨L, hL⟩ := P.exists_matchingCartanRayDerivatives_of_casimir hh hα hb hc ha μ hD hθ hclass
  obtain ⟨m, hm, hm₀, he⟩ := P.exists_rankOneCartanRayHalfDensity hh hα hb hc ha L
  have hw : P.HasWeightedCartanRayNumerators hh hα hb hc ha L θ (rayMul m 1 F) (rayMul m (-1) N) := by
    unfold HasCartanRayNumerators at hray
    unfold HasWeightedCartanRayNumerators
    filter_upwards [hray, he] with p hp hδ
    intro hq
    have hv : (Coord(hc, ha) (p.1, rankOneCartanRay p.2)).val =
        (p.1.val : R.lieAlgebra) + rankOneNormalVector (R := R) P.coroot P.positive
          (R.daggerLie P.positive) p.2 := by
      let r := rankOneCartanRay p.2
      change (p.1.val : R.lieAlgebra) + (r 0 • P.positive + r 1 • R.daggerLie P.positive +
        r 2 • (P.coroot : R.lieAlgebra)) = _
      by_cases h : 0 < p.2 <;> simp [r, rankOneCartanRay, rankOneNormalVector, h, sub_eq_add_neg]
    rw [weightedSliceValue_eq_exp, hδ hq, hv, smul_comm, hp hq]
    rcases lt_or_gt_of_ne hq with hneg | hpos
    · simp [rayMul, hneg.not_gt, Complex.real_smul, Real.sq_sqrt (neg_pos.mpr hneg).le, abs_of_neg hneg]
    · simp [rayMul, hpos, Complex.real_smul, Real.sq_sqrt hpos.le, abs_of_pos hpos]
  have hmatch := hL _ _ (contDiff_rayMul hm 1 hF) (contDiff_rayMul hm (-1) hN) hw
  have hpos : ∀ᶠ z in 𝓝 (0 : Z), 0 < m (z,0) :=
    (show Continuous (fun z : Z => m (z,0)) by fun_prop).continuousAt.eventually (lt_mem_nhds hm₀)
  filter_upwards [hmatch, hpos] with z hz hp
  rw [derivative_rayMul hm _ hF, derivative_rayMul hm _ hN] at hz
  exact smul_right_injective ℂ hp.ne' hz

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
