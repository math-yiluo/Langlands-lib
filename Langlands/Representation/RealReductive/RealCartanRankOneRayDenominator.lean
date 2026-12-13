import Langlands.Representation.RealReductive.CayleyQuadraticFactor
import Langlands.Representation.RealReductive.CayleyDiscriminant
import Langlands.Representation.RealReductive.RealCartanRankOneCoordinates
import Langlands.Representation.RealReductive.RealCartanRootCayley
import Langlands.Representation.Archimedean.RankOneWallMatching
import Langlands.Analysis.LocalSmoothCutoff

/-! # Leading derivatives and common normalization on the rank-one rays -/

set_option autoImplicit false
noncomputable section

open Filter Set Topology
open scoped ContDiff
open Langlands.Archimedean Langlands.Analysis

namespace Langlands.RealReductive

section Quadratic

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem divide_wall {A : Y × ℝ → ℂ} (hA : ContDiff ℝ ∞ A) (hz : ∀ y, A (y,0) = 0) :
    ∃ B : Y × ℝ → ℂ, ContDiff ℝ ∞ B ∧ (∀ p, A p = (p.2 : ℂ) * B p) ∧
      rankOneWallDerivative A 0 = B 0 := by
  let l := ContinuousLinearMap.snd ℝ Y ℝ
  have hl : l ≠ 0 := fun h => one_ne_zero (show (1 : ℝ) = 0 from DFunLike.congr_fun h (0, 1))
  obtain ⟨u, hu, he⟩ := GMFamily.smooth_factor_hyperplanes ({()} : Finset Unit) (fun _ => l)
    (fun _ _ => hl) (by simp) hA (fun _ _ => by
      rintro ⟨y, t⟩ (ht : t = 0)
      simp [ht, hz])
  let B (p : Y × ℝ) := Complex.I * u p
  have hB : ContDiff ℝ ∞ B := contDiff_const.mul hu
  have heq (p : Y × ℝ) : A p = (p.2 : ℂ) * B p := by
    simpa [B, GMFamily.imaginaryFactor, l, mul_assoc, mul_left_comm] using he p
  refine ⟨B,hB,heq,?_⟩
  have hd : DifferentiableAt ℝ (fun t : ℝ => B (0,t)) 0 :=
    (hB.differentiable (by simp) _).comp 0
      (show DifferentiableAt ℝ (fun t : ℝ => ((0 : Y),t)) 0 by fun_prop)
  unfold rankOneWallDerivative
  simp_rw [heq]
  simpa using! (((hasDerivAt_id' (0 : ℝ)).ofReal_comp).mul hd.hasDerivAt).deriv

omit [NormedSpace ℝ Y] in
private theorem wall_limit {F D : Y × ℝ → ℂ} {q : ℝ → ℝ}
    (hF : Continuous F) (hD : Continuous D) (hq : Continuous q) (hq0 : q 0 = 0)
    (he : ∀ᶠ p in 𝓝 (0 : Y × ℝ), p.2 ≠ 0 → F p = D (p.1, q p.2)) : F 0 = D 0 := by
  have hl : Tendsto (fun t : ℝ => F (0,t)) (𝓝[≠] 0) (𝓝 (F 0)) :=
    (hF.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt
  have hr : Tendsto (fun t : ℝ => D (0,q t)) (𝓝[≠] 0) (𝓝 (D (0,q 0))) :=
    (hD.comp (continuous_const.prodMk hq)).continuousAt.continuousWithinAt
  have hp : Tendsto (fun t : ℝ => ((0 : Y),t)) (𝓝[≠] 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).continuousAt.continuousWithinAt
  rw [hq0] at hr
  apply tendsto_nhds_unique _ hr
  apply hl.congr'
  filter_upwards [hp.eventually he, self_mem_nhdsWithin] with t ht ht'
  exact ht ht'

variable [FiniteDimensional ℝ Y]

/-- If the squares on the two axes come from a single discriminant,
the first normal derivatives fix the constants in their common factor. -/
theorem exists_normalized_quadratic_multiplier {W : Y × ℝ → ℝ} (hW : ContDiff ℝ ∞ W)
    {A B : Y × ℝ → ℂ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hz : ∀ y, A (y,0) = 0) (hd : rankOneWallDerivative A 0 ≠ 0)
    {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (he : ∀ p : Y × ℝ, A p ^ 2 = a * W (p.1, p.2 ^ 2))
    (he' : ∀ p : Y × ℝ, B p ^ 2 = b * W (p.1, -(p.2 ^ 2))) :
    rankOneWallDerivative B 0 ≠ 0 ∧ ∃ M : Y × ℝ → ℂ, ContDiff ℝ ∞ M ∧ M 0 = 1 ∧
      ∀ᶠ p : Y × ℝ in 𝓝 0, p.2 ≠ 0 →
        M (p.1, p.2 ^ 2) * A p = p.2 * rankOneWallDerivative A 0 ∧
        M (p.1, -(p.2 ^ 2)) * B p = p.2 * rankOneWallDerivative B 0 := by
  have hz' (y : Y) : B (y,0) = 0 := by
    have hw : (W (y,0) : ℂ) = 0 := by
      apply (mul_eq_zero.mp _).resolve_left ha
      simpa [hz] using (he (y,0)).symm
    exact sq_eq_zero_iff.mp (by simpa [hw] using he' (y,0))
  obtain ⟨F,hF,hFA,hF₀⟩ := divide_wall hA hz
  obtain ⟨H,hH,hHB,hH₀⟩ := divide_wall hB hz'
  obtain ⟨c,D,hc,hD,_,hD₀,hq⟩ := exists_common_quadratic_factor hW hF.continuous hH.continuous
    (hF₀ ▸ hd) ha hb (fun p => by rw [← hFA, he]) (fun p => by
      rw [mul_pow, ← Complex.ofReal_pow, sq_abs, Complex.ofReal_pow, ← mul_pow, ← hHB, he'])
  have hFD : F 0 = D 0 := wall_limit hF.continuous hD.continuous
    (continuous_id.pow 2) (by simp) (hq.mono fun p hp ht => (hp ht).2.2.1)
  have hHD : H 0 = c * D 0 := wall_limit hH.continuous (continuous_const.mul hD.continuous)
    (continuous_id.pow 2).neg (by simp) (hq.mono fun p hp ht => (hp ht).2.2.2)
  rw [hH₀,hF₀,hFD,hHD]
  have ho : IsOpen {p | D p ≠ 0} := isOpen_ne_fun hD.continuous continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hD₀)
  obtain ⟨v, _, hv, _, hm⟩ := exists_contDiff_cutoff_smul ho (isCompact_closedBall _ _) hball
    ((contDiffOn_const (c := D 0)).mul (hD.contDiffOn.inv (fun p hp => hp)))
  refine ⟨mul_ne_zero hc hD₀, _, hm, ?_, ?_⟩
  · rw [hv (Metric.mem_closedBall_self hr.le), Pi.one_apply, one_smul, Pi.inv_apply, mul_inv_cancel₀ hD₀]
  have hpos : Tendsto (fun p : Y × ℝ => (p.1, p.2 ^ 2)) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_fst.prodMk (continuous_snd.pow 2) :
      Continuous (fun p : Y × ℝ => (p.1,p.2 ^ 2))).tendsto 0
  have hneg : Tendsto (fun p : Y × ℝ => (p.1, -(p.2 ^ 2))) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_fst.prodMk (continuous_snd.pow 2).neg :
      Continuous (fun p : Y × ℝ => (p.1,-(p.2 ^ 2)))).tendsto 0
  have hv' := Metric.closedBall_mem_nhds (0 : Y × ℝ) hr
  filter_upwards [hq,hpos.eventually hv',hneg.eventually hv'] with p hp hp₁ hp₂ ht
  rw [hv hp₁, hv hp₂, Pi.one_apply, Pi.one_apply, one_smul, one_smul, hFA, hHB,
    (hp ht).2.2.1, (hp ht).2.2.2]
  have hn₁ : D (p.1, p.2 ^ 2) ≠ 0 := hball hp₁
  have hn₂ : D (p.1, -(p.2 ^ 2)) ≠ 0 := hball hp₂
  simp only [Pi.inv_apply]
  constructor <;> field_simp

end Quadratic

namespace RealReductiveGroup.RealCartanRootTriple

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

open private lie_sum_cartan lie_sum_compactDirection from
  Langlands.Representation.RealReductive.RealCartanRootCayley

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  (P : R.RealCartanRootTriple h α)
  (hh : R.IsThetaStableCartan h) (hα : R.IsRealCartanRoot h α)
  {b : R.cartanSubgroup h} (hb : IsRankOneCartanWall α b)

local notation "Z" => rankOneRootKernel α

/-- The group argument along a wall and one fixed normal vector. -/
def rankOneRayPoint (b : R.cartanSubgroup h) (X : R.lieAlgebra) (p : Z × ℝ) : G :=
  (b : G) * R.exp ((p.1.val : R.lieAlgebra) + p.2 • X)

/-- A smooth denominator on a Cartan ray whose square is proportional
to the group discriminant by a nonzero constant. -/
def IsRankOneRayDenominator (b : R.cartanSubgroup h) (X : R.lieAlgebra) (D : Z × ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ D ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ p : Z × ℝ,
    D p ^ 2 = c * R.weylDiscriminant (rankOneRayPoint b X p)

include hh hα hb in
set_option maxHeartbeats 1300000 in
theorem exists_rankOneRayDiscriminant (hR : R.IsConnectedRealPoints) :
    ∃ W : Z × ℝ → ℝ, ContDiff ℝ ∞ W ∧ ∀ p : Z × ℝ,
      W (p.1, p.2 ^ 2) = R.weylDiscriminant (rankOneRayPoint b P.coroot p) ∧
      W (p.1, -(p.2 ^ 2)) = R.weylDiscriminant (rankOneRayPoint b P.compactDirection p) := by
  let U := (-(1/2) : ℝ) • (P.positive + R.daggerLie P.positive)
  let K := (h.toSubmodule.subtype.comp (rankOneRootKernel α).subtype).toContinuousLinearMap
  have hu : R.adjoint (b : G) U = U := by
    apply R.mem_fixedSubalgebra.mp
    exact (R.fixedSubalgebra (b : G)).smul_mem _ ((R.fixedSubalgebra (b : G)).add_mem
      (P.rankOneWallPositive hh hα hb).property (P.rankOneWallNegative hh hα hb).property)
  have h₁ : ⁅U, (P.coroot : R.lieAlgebra)⁆ = P.compactDirection := by
    unfold U
    rw [smul_lie, lie_sum_cartan P, P.coroot_value]
    module
  have h₂ : ⁅U, P.compactDirection⁆ = (P.coroot : R.lieAlgebra) := by
    unfold U
    rw [smul_lie, lie_sum_compactDirection P]
    module
  have hK (z : Z) : ⁅U,K z⁆ = 0 := by
    change ⁅U,(z.val : R.lieAlgebra)⁆ = 0
    unfold U
    rw [smul_lie, lie_sum_cartan P, show (α z.val).re = 0 from z.property]
    simp
  obtain ⟨W,hW,he⟩ := exists_cayley_discriminant hR hu h₁ h₂ K hK
  exact ⟨W,hW,fun p => he p.1 p.2⟩

include hh hα hb in
/-- A simple zero on the split ray gives a simple zero on the compact ray.
The same smooth function, evaluated at opposite squares, reduces each
denominator to its linear term. -/
theorem exists_rankOneRayMultiplier (hR : R.IsConnectedRealPoints)
    {A B : Z × ℝ → ℂ} (hA : IsRankOneRayDenominator b P.coroot A)
    (hB : IsRankOneRayDenominator b P.compactDirection B)
    (hz : ∀ z, A (z,0) = 0) (hd : rankOneWallDerivative A 0 ≠ 0) :
    rankOneWallDerivative B 0 ≠ 0 ∧ ∃ M : Z × ℝ → ℂ, ContDiff ℝ ∞ M ∧ M 0 = 1 ∧
      ∀ᶠ p : Z × ℝ in 𝓝 0, p.2 ≠ 0 →
        M (p.1, p.2 ^ 2) * A p = p.2 * rankOneWallDerivative A 0 ∧
        M (p.1, -(p.2 ^ 2)) * B p = p.2 * rankOneWallDerivative B 0 := by
  obtain ⟨W,hW,h⟩ := P.exists_rankOneRayDiscriminant hh hα hb hR
  obtain ⟨hA,a,ha,he⟩ := hA
  obtain ⟨hB,c,hc,hf⟩ := hB
  exact exists_normalized_quadratic_multiplier hW hA hB hz hd ha hc
    (fun p => by rw [he, (h p).1]) (fun p => by rw [hf, (h p).2])

end RealReductiveGroup.RealCartanRootTriple
end Langlands.RealReductive
