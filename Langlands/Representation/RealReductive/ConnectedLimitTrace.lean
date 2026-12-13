import Langlands.Representation.RealReductive.ConnectedLimitPrimaryReduction
import Langlands.Representation.RealReductive.HarishChandraIntegratedIntertwiner
import Langlands.Representation.RealReductive.HarishChandraModuleEquivalence
import Langlands.Representation.RealReductive.IrreducibleUnitaryMultiplicityProof
import Langlands.Representation.RealReductive.LimitCompactCartanLocalTraceCharacter
import Langlands.Representation.RealReductive.NondegenerateLimitAdmissibility
import Langlands.Representation.RealReductive.TensorKTypeMultiplicityBound

/-! # The trace functional of a connected limit of discrete series -/

noncomputable section

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {lam : 𝔱 →ₗ[ℝ] ℂ}
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {δ : HilbertRepresentation.{v, w} G}

namespace RealReductiveGroup.IsLimitOfDiscreteSeries

set_option maxHeartbeats 1000000 in
/-- The compact-type multiplicity bound passes from the discrete-series seed to
its translation, even for a nonunitary Hilbert realization of the latter. -/
theorem exists_multiplicityBound [ConnectedSpace G] (hlim : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ) :
    ∃ C : ℝ, HasKTypeMultiplicityBound R δ C := by
  have hadm := R.isAdmissibleLC_of_isLimitOfDiscreteSeries hlim
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan hlim.1
  obtain ⟨-, -, -, -, _, -, -, -, mS, bS, m, π, hdisc, F, hfin, -, ξ, -,
    ρδ, dδ, ρπ, dπ, ρF, dF, hδ, hπ, hF, -, hT⟩ := hlim
  let := hfin
  have hunit : π.IsUnitary := fun g => hdisc.2.2.2.2.2.1.1 ⟨g, h₀.symm ▸ Subgroup.mem_top g⟩
  obtain ⟨hadmπ, C, hC⟩ := irreducibleUnitaryMultiplicity A G R π hunit hdisc.2.2.2.2.1
  have hi : R.IsAdmissibleHilbertTensoringImage π F δ ξ := by
    refine ⟨hadm, ?_⟩
    have eδ := isHarishChandraModuleOf_harishChandra R δ.toFrechet
    have eπ := isHarishChandraModuleOf_harishChandra R π.toFrechet
    have eF := isHarishChandraModuleOf_harishChandra R F.toFrechet
    rw [eδ.compactAction_eq hδ, eδ.lieAction_eq hδ, eπ.compactAction_eq hπ,
      eπ.lieAction_eq hπ, eF.compactAction_eq hF, eF.lieAction_eq hF]
    exact hT
  exact ⟨_, hi.hasKTypeMultiplicityBound hadmπ hC⟩

variable [ConnectedSpace G] (hlim : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ)
  [mS : MeasurableSpace R.zeroGroup] [bS : BorelSpace R.zeroGroup]
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}

include hlim in
/-- All slice tests act by trace-class operators on a connected limit. -/
theorem traceClass (f : TestFunction R χ) : IsTraceClass (integratedOperator δ μ f) := by
  obtain ⟨_, hC⟩ := hlim.exists_multiplicityBound
  exact isTraceClass_integrated_sliceTest R R.isInnerType_of_connectedSpace δ hC μ f

/-- The trace of the integrated action of a connected limit, linear in the slice test. -/
def traceLinear (h : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ) : TestFunction R χ →ₗ[ℂ] ℂ where
  toFun f := operatorTrace (integratedOperator δ μ f)
  map_add' f g := by
    change operatorTrace (integratedOperatorLinear δ μ (f + g)) = _
    rw [map_add]
    exact operatorTrace_add _ _ (h.traceClass μ f) (h.traceClass μ g)
  map_smul' c f := by
    change operatorTrace (integratedOperatorLinear δ μ (c • f)) = _
    rw [map_smul]
    exact operatorTrace_smul c _ (h.traceClass μ f)

set_option maxHeartbeats 800000 in
include hlim in
/-- The trace has a continuous local density at all regular points. The same
density gives the compact Cartan formula. -/
theorem exists_localTrace (χ : R.splitComponent →* ℂˣ) :
    ∃ Θ : G → ℂ, R.IsCompactCartanLocalTraceCharacter 𝔱 lam Δ δ χ μ Θ := by
  have hmeas : mS = borel R.zeroGroup := bS.measurable_eq
  subst mS
  exact hlim.exists_compactCartanLocalTraceCharacter (μ := μ) (χ := χ) (fun f => hlim.traceClass μ f)

end RealReductiveGroup.IsLimitOfDiscreteSeries

end Langlands.RealReductive
