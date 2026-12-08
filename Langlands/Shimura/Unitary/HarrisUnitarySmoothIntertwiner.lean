import Langlands.Shimura.Unitary.HarrisUnitarySmoothProjection

/-! # Smooth regularity of intertwiners of compact quotient realizations -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Filter
open scoped ContDiff Manifold Matrix.Norms.Operator NNReal ENNReal Pointwise Topology

namespace Langlands.Shimura

open Langlands.LinearLieGroup Langlands.QuotientIntegration

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {Δ Δ' : Subgroup (HarrisUnitaryGroup n I d)}
  [DiscreteTopology Δ] [CompactSpace (LeftQuotient Δ)]
  [DiscreteTopology Δ'] [CompactSpace (LeftQuotient Δ')]
  (L : HarrisUnitaryQuotientL2 n I d Δ) (L' : HarrisUnitaryQuotientL2 n I d Δ')
  (T : Lp ℂ 2 L.measure →L[ℂ] Lp ℂ 2 L'.measure)
  (hT : ∀ (g : HarrisUnitaryGroup n I d) (x : Lp ℂ 2 L.measure),
    T (L.rightAction g x) = L'.rightAction g (T x))

local notation "G" => HarrisUnitaryGroup n I d
local notation "S" => harrisUnitarySmoothQuotient n I d Δ
local notation "S'" => harrisUnitarySmoothQuotient n I d Δ'
local notation "hU" => isExpLieAlgebra_of_isClosed (HarrisUnitaryGroup n I d)
  (isClosed_harrisUnitaryGroup n I d)

private local instance : LocallyCompactSpace (HarrisUnitaryGroup n I d) := (hU).locallyCompactSpace
private local instance : SecondCountableTopology (HarrisUnitaryGroup n I d) :=
  secondCountableTopology_subgroup _
private local instance : MeasurableSpace (HarrisUnitaryGroup n I d) := borel _
private local instance : BorelSpace (HarrisUnitaryGroup n I d) := ⟨rfl⟩

private local instance : AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup _
private local instance : AddCommGroup (harrisUnitarySmoothQuotient n I d Δ') :=
  Submodule.addCommGroup _

include hT in
private theorem mem_range_smoothEmbedding_of_intertwines (F : S) :
    T (L.smoothEmbedding F) ∈ LinearMap.range L'.smoothEmbedding := by
  let : ChartedSpace (HarrisUnitaryLieModel n I d) (HarrisUnitaryGroup n I d) := (hU).chartedSpace
  obtain ⟨c, hc, hν⟩ := exists_harrisUnitaryQuotientL2_isCompatible Δ L
  let μ₀ : Measure G := c • Measure.haar
  have : μ₀.IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul _ hc
  obtain ⟨m, φ, u, hφ, hF⟩ := exists_harrisUnitarySmoothQuotient_eq_sum Δ μ₀ F
  let z (i : Fin m) : Lp ℂ 2 L.measure :=
    ∫ g, φ i g • L.rightAction g (L.smoothEmbedding (u i)) ∂μ₀
  have hφi (i : Fin m) : Integrable (φ i) μ₀ :=
    (hφ i).1.continuous.integrable_of_hasCompactSupport (hφ i).2
  have hz (i : Fin m) : (z i : LeftQuotient Δ → ℂ) =ᵐ[L.measure]
      harrisUnitaryQuotientConvolution Δ μ₀ (φ i) (u i).val :=
    (harrisUnitaryQuotientL2_integral_ae_eq Δ μ₀ L (hφi i) (L.smoothEmbedding (u i))).2.trans
      (EventuallyEq.of_eq (harrisUnitaryQuotientConvolution_congr Δ μ₀ hν (φ i)
        (L.smoothEmbedding_apply (u i))))
  have hsum : L.smoothEmbedding F = ∑ i, z i := by
    apply Lp.ext
    refine (L.smoothEmbedding_apply F).trans ((Lp.coeFn_fun_finsetSum _ z).trans ?_).symm
    filter_upwards [eventually_all.mpr hz] with q hq
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    simp only [hq]
    change (∑ i, harrisUnitaryQuotientConvolution Δ μ₀ (φ i) (u i).val (leftQuotientMap Δ g)) =
      F.val (leftQuotientMap Δ g)
    rw [show (∑ i, harrisUnitaryQuotientConvolution Δ μ₀ (φ i) (u i).val (leftQuotientMap Δ g)) =
      ∑ i, harrisUnitaryRightConvolution Δ μ₀ (φ i) (u i).val g from
      Finset.sum_congr rfl fun i _ => harrisUnitaryQuotientConvolution_mk Δ μ₀
        (φ i) (u i).val g]
    exact (hF g).symm
  have hTz (i : Fin m) : T (z i) =
      ∫ g, φ i g • L'.rightAction g (T (L.smoothEmbedding (u i))) ∂μ₀ := by
    change T (∫ g, φ i g • L.rightAction g (L.smoothEmbedding (u i)) ∂μ₀) = _
    rw [← ContinuousLinearMap.integral_comp_comm _
      (harrisUnitaryQuotientL2_integral_ae_eq Δ μ₀ L (hφi i) (L.smoothEmbedding (u i))).1]
    exact integral_congr_ae (Eventually.of_forall fun g => by
      change T (φ i g • L.rightAction g (L.smoothEmbedding (u i))) = _
      rw [map_smul, hT])
  choose v hv using fun i => exists_harrisUnitaryQuotientL2_integral_eq Δ' L' μ₀
    (hφ i).1 (hφ i).2 (T (L.smoothEmbedding (u i)))
  exact ⟨∑ i, v i, by rw [map_sum, hsum, map_sum]; simp only [hTz, hv]⟩

/-- A bounded intertwiner of right regular actions on compact matrix
unitary quotients restricts to a linear map of smooth functions. -/
def harrisUnitarySmoothIntertwiner : S →ₗ[ℂ] S' :=
  (LinearEquiv.ofInjective L'.smoothEmbedding L'.smoothEmbedding_injective).symm.toLinearMap.comp
    ((T.toLinearMap.comp L.smoothEmbedding).codRestrict L'.smoothEmbedding.range
      (mem_range_smoothEmbedding_of_intertwines L L' T hT))

theorem smoothEmbedding_harrisUnitarySmoothIntertwiner (F : S) :
    L'.smoothEmbedding (harrisUnitarySmoothIntertwiner L L' T hT F) = T (L.smoothEmbedding F) :=
  congrArg Subtype.val
    ((LinearEquiv.ofInjective L'.smoothEmbedding L'.smoothEmbedding_injective).apply_symm_apply _)

end Langlands.Shimura
