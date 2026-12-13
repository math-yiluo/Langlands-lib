import Langlands.Representation.RealReductive.CasimirDensityRegularizationStatement
import Langlands.Representation.RealReductive.DiscreteSeriesHilbertCoefficientsProof
import Langlands.Representation.RealReductive.CasimirCoefficientCutoff
import Langlands.Representation.RealReductive.CartanTubeGeometry
import Langlands.Representation.RealReductive.CartanWaveCompactOrbit
import Langlands.Representation.RealReductive.CompactDistributionSpectrum

namespace Langlands.RealReductive
open MeasureTheory
open Langlands.LinearLieGroup
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing
set_option autoImplicit false
universe u v w
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem casimirDensityRegularization (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] :
    CasimirDensityRegularizationStatement.{u,v,w} R := by
  intro B N Y s hY _hΩ μ hμ h _hh ha α
  let := R.t2Space
  let : ChartedSpace R.lieAlgebra G := R.expChartedSpace
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let e : (⊤ : Subgroup G) ≃* G := Subgroup.topEquiv
  let eh : (⊤ : Subgroup G) ≃ₜ G :=
    ⟨e.toEquiv, continuous_subtype_val, continuous_id.subtype_mk _⟩
  let em := eh.toMeasurableEquiv
  let ν := μ.map em
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μ continuous_subtype_val
    (continuous_id.subtype_mk _)
  let : ν.IsMulRightInvariant := R.isMulRightInvariant_of_isHaarMeasure ν
  let : ν.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant ν
  let a : R.kFiniteDistributionAlgebra.toSubmodule := ⟨R.densityOperator h, ha⟩
  have hmem : a ∈ ⨆ t, B.compactDistributionEigenspace ν t := by
    rw [B.iSup_compactDistributionEigenspace_eq_top ν]
    exact Submodule.mem_top
  obtain ⟨b, hb, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ a).mp hmem
  have heq : R.densityOperator h = ∑ i ∈ b.support, (b i : Module.End ℂ R.smoothTestFunctions) := by
    have hval := congrArg Subtype.val hsum.symm
    rw [Finsupp.sum, Submodule.coe_sum] at hval
    exact hval
  let ψ := fun i => B.shiftedWaveConvolution ν i α (b i)
  let φ : R.biKFiniteTestFunctions := ∑ i ∈ b.support, ψ i
  have hsupp : tsupport (φ : G → ℂ) ⊆ R.cartanTube B α.radius := by
    apply closure_minimal _ (B.isCompact_cartanTube _).isClosed
    intro x hx
    by_contra hn
    apply hx
    simp only [φ, Submodule.coe_sum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => image_eq_zero_of_notMem_tsupport (fun hi =>
      hn (B.tsupport_shiftedWaveConvolution_subset ν i α (b i) hi))
  let S := R.cartanTube B (1 + (α.radius + 1))
  have hS : IsCompact S := B.isCompact_cartanTube _
  have hact (q : R.smoothTestFunctions) (z : ℂ)
      (hq : Set.EqOn (R.envelopingTestAction (R.casimir Y s) q : G → ℂ)
        ((z • q : R.smoothTestFunctions) : G → ℂ) S) :
      (∫ g, (φ : G → ℂ) g * (q : G → ℂ) g ∂ν) =
        α.transform z * R.distributionPairing (R.densityOperator h) q := by
    have hi (i : ℝ) : Integrable (fun g => (ψ i : G → ℂ) g * (q : G → ℂ) g) ν :=
      ((ψ i).2.1.1.continuous.mul q.2.1.continuous).integrable_of_hasCompactSupport
        (ψ i).2.1.2.mul_right
    simp only [φ, Submodule.coe_sum, Finset.sum_apply, Finset.sum_mul]
    rw [integral_finsetSum _ (fun i _ => hi i), RealReductiveGroup.distributionPairing,
      dite_eq_left q.property, heq, LinearMap.sum_apply, Submodule.coe_sum, Finset.sum_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ =>
      B.integral_shiftedWaveConvolution_mul ν hY α (b i)
        ((B.mem_compactDistributionEigenspace ν).mp (hb i)) q z hq
  refine ⟨φ, hsupp, ?_⟩
  intro V hV ρ dπ hπ c hc T hT x y hy
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℂ)).mpr fun F => ?_
  have heig : UniversalEnvelopingAlgebra.lift ℂ dπ (R.casimir Y s) x = c • x := by
    rw [hc]; rfl
  obtain ⟨q, U, hU, hsub, hq, he⟩ := RealReductiveGroup.exists_smoothTest_casimir_coefficient
    hπ F (ContinuousLinearMap.id ℝ ℂ) Y s x (z' := c) heig (fun _ => rfl)
    ((hS.union R.isCompact_maximalCompact).union (B.isCompact_cartanTube α.radius))
  have hK : (R.maximalCompact : Set G) ⊆ U := fun _ hg => hsub (.inl (.inr hg))
  have hval := hy F q q.property (Filter.eventuallyEq_iff_exists_mem.mpr
    ⟨U, hU.mem_nhdsSet.mpr hK, fun _ hg => hq hg⟩)
  rw [map_smul, smul_eq_mul, hval, ← hact q c (he.mono (fun _ hg => hsub (.inl (.inl hg)))),
    show ν = μ.map em from rfl, integral_map_equiv em, (hT x.val).2, ← F.integral_comp_comm (hT x.val).1]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
  change F ((φ : G → ℂ) g • V.action g x.val) = (φ : G → ℂ) g * (q : G → ℂ) g
  rw [map_smul, smul_eq_mul]
  by_cases hg : (φ : G → ℂ) g = 0
  · rw [hg, zero_mul, zero_mul]
  exact congrArg ((φ : G → ℂ) g * ·) (hq (hsub (.inr (hsupp (subset_tsupport _ hg))))).symm
end Langlands.RealReductive
