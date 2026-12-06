import Langlands.Shimura.PEL.HarrisTemperedCohomologyVanishingInputs
import Langlands.Shimura.PEL.HarrisGKReindexedSplitSpectrum
import Langlands.Shimura.PEL.HarrisGKSubmoduleProof
import Langlands.Shimura.PEL.HarrisNormOneConstituentCohomology
import Langlands.Shimura.PEL.HarrisNormOneReindexedDifferential
import Langlands.Representation.Archimedean.RealLargeLanglandsQuotientReduction

/-! # Tempered Harris representations with the coefficient infinitesimal character -/

noncomputable section

open NumberField Algebra MeasureTheory Langlands.Archimedean Langlands.FiniteVectors
open scoped Classical ENNReal TensorProduct InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Shimura.KottwitzReal

open Langlands.Algebra.RankOneMatrix
open UniversalEnvelopingAlgebra

universe u v w a h

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "U" => normOneUnitary σ
local notation "𝔤" => D.complexLieAlgebra
local notation "K∞" => D.archimedeanCentralizer C

section Projection

variable {D C} {P : RealRepresentation.{u,v,w,h} D C}
  {χ : Subgroup.center (AlgebraInvolution.Points D.rationalInvolution ℝ) →* ℂˣ}
  (hχ : HasCentralCharacter D.rationalInvolution P.linearAction χ) (hP : P.IsUnitaryOnNormOne)

private theorem exists_constituent_projecting_nonzero
    (x : P.finitePart.toSubmodule) (hx : x ≠ 0) :
    ∃ V : P.NormOneUnitarySubspace,
      Langlands.Analysis.IsIrreducibleSubrepresentation
        (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp P.normOneUnitaryAction) V.carrier ∧
      V.finiteProjection hχ hP x ≠ 0 := by
  have hirr := P.isTopologicallyIrreducible_normOne hχ
  have hr : IsTopologicallyIrreducible P.normOneUnitaryAction ∨
      Nonempty (UnitaryIndexTwoSplitting P.normOneAction U) := by
    rcases normOneUnitary_eq_top_or_index_eq_two D.rationalInvolution with htop | htwo
    · refine Or.inl ⟨hirr.1, fun M hM hstable => hirr.2 M hM ?_⟩
      intro g y hy
      exact hstable ⟨g, by rw [htop]; exact Subgroup.mem_top g⟩ y hy
    · exact irreducible_or_unitaryIndexTwoSplitting P.normOneAction U htwo hP hirr
  rcases hr with hU | hS
  · let V : P.NormOneUnitarySubspace := ⟨⊤, isClosed_univ, fun _ _ _ => Submodule.mem_top⟩
    let : Nontrivial P.Space := hU.1
    refine ⟨V, ⟨V.closed, top_ne_bot, V.invariant, ?_⟩, ?_⟩
    · exact fun M _ hM hstable => hU.2 M hM hstable
    · have hself : V.finiteProjection hχ hP x = x := by
        apply Subtype.ext
        exact Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
      rwa [hself]
  · rcases hS with ⟨S⟩
    let V : P.NormOneUnitarySubspace :=
      ⟨S.summand, S.irreducible_summand.1, S.irreducible_summand.2.2.1⟩
    by_cases hV : V.finiteProjection hχ hP x = 0
    · refine ⟨V.orthogonal hP, S.irreducible_orthogonal, ?_⟩
      intro hz
      have hsum := V.finiteProjection_add_orthogonal hχ hP x
      rw [hV, hz, add_zero] at hsum
      exact hx hsum.symm
    · exact ⟨V, S.irreducible_summand, hV⟩

end Projection

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]

section RankOne

variable {r : ℕ} (D₁ : CentralSimpleUnitaryData E F A (r + 2))
  {Φ₁ : (E →+* ℝ) → (F →+* ℂ)} (C₁ : HarrisSignatureCharts D₁.toSecondKindInvolution (r + 2) Φ₁)
  (ρ₁ : (D₁.rationalInvolution.baseChange L).AlgebraicRepresentation W)

local notation "d₁" => C₁.distinguished
local notation "𝔤₁" => D₁.complexLieAlgebra
local notation "K₁" => D₁.archimedeanCentralizer C₁
local notation "U₁" => normOneUnitary D₁.rationalInvolution

private theorem harrisTemperedCohomologicalDiscreteSeries_rankOne [FiniteDimensional L W] :
    HarrisTemperedCohomologicalDiscreteSeriesStatement.{u,v,w,a,h} D₁ C₁ ρ₁ := by
  intro hcoeff χ _hχ μ hμ P hχP htemp hdual _i _hcoh
  let : μ.IsHaarMeasure := hμ
  obtain ⟨M, hMadd, hMmod, ρM, πM, hgk, hirr, _hadm, f, hfinj, hfK, hfL⟩ :=
    harrisGKSubmodule D₁ C₁ P htemp.1 χ⁻¹ hχP
  let := hMadd
  let := hMmod
  let : Nontrivial M := hirr.1
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : M)
  have hfx : f x₀ ≠ 0 := fun hz => hx₀ (hfinj (hz.trans f.map_zero.symm))
  obtain ⟨V, hV, hVx⟩ := exists_constituent_projecting_nonzero hχP htemp.1 (f x₀) hfx
  let Vfin := (V.finiteSubrepresentation hχP htemp.1).toSubmodule
  let fV : M →ₗ[ℂ] Vfin :=
    ((V.finiteProjection hχP htemp.1).codRestrict Vfin
      (V.finiteProjection_mem hχP htemp.1)).comp f
  have hfVK (k : K₁) (x : M) :
      fV (ρM k x) = (V.finiteSubrepresentation hχP htemp.1).toRepresentation k (fV x) := by
    apply Subtype.ext
    change V.finiteProjection hχP htemp.1 (f (ρM k x)) =
      P.compactAction k (V.finiteProjection hχP htemp.1 (f x))
    rw [hfK, V.finiteProjection_commutes_compact]
  have hfVL (X : 𝔤₁) (x : M) :
      fV (πM X x) = V.finiteLie hχP htemp.1 X (fV x) := by
    apply Subtype.ext
    change V.finiteProjection hχP htemp.1 (f (πM X x)) =
      P.lie X (V.finiteProjection hχP htemp.1 (f x))
    rw [hfL, V.finiteProjection_commutes_lie]
  let ξ := contragredientLie (D₁.coefficientLie ρ₁)
  let : Nontrivial (ℂ ⊗[L] W) := nontrivial_of_isIrreducibleCoefficient D₁ ρ₁ hcoeff
  have hcenter (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔤₁)) :
      ∃ c : ℂ, lift ℂ πM z = c • 1 ∧ lift ℂ ξ z = c • 1 := by
    obtain ⟨c, hcξ, hcP⟩ := hdual z
    refine ⟨c, LinearMap.ext fun x => hfinj ?_, hcξ⟩
    have he := envelopingAction_intertwine πM P.lie f hfL (z : UniversalEnvelopingAlgebra ℂ 𝔤₁) x
    change f (lift ℂ πM z x) = lift ℂ P.lie z (f x) at he
    rw [hcP] at he
    simpa only [LinearMap.smul_apply, Module.End.one_apply, map_smul] using he
  let : Fintype I := Fintype.ofFinite I
  let e := Fintype.equivFin I
  let π := harrisReindexedLieAction D₁ C₁ e πM
  obtain ⟨hfinite, hgap⟩ := harrisReindexedLieAction_finite_split_gap e ρM πM ξ hgk hirr hcenter
  let : FiniteDimensional ℂ (M ⧸ positiveCoinvariantSpan (π.comp (harrisWittLie (e d₁) r))) :=
    hfinite
  let eH := harrisUnitaryReindex (n := r + 2) e d₁
  let eK := harrisUnitaryCompactReindex (n := r + 2) e d₁
  let : MeasurableSpace (HarrisUnitaryGroup (r + 2) I d₁) := borel _
  let : BorelSpace (HarrisUnitaryGroup (r + 2) I d₁) := ⟨rfl⟩
  let : MeasurableSpace (HarrisUnitaryGroup (r + 2) (Fin (Fintype.card I)) (e d₁)) := borel _
  let : BorelSpace (HarrisUnitaryGroup (r + 2) (Fin (Fintype.card I)) (e d₁)) := ⟨rfl⟩
  let η := Measure.map (D₁.harrisNormOneGroupChart C₁) (μ.comap (U₁).subtype)
  let : η.IsHaarMeasure :=
    RealRepresentation.NormOneUnitarySubspace.isHaarMeasure_chart (D := D₁) (C := C₁) μ
  let ν := Measure.map eH η
  let : ν.IsHaarMeasure := eH.toMulEquiv.isHaarMeasure_map η eH.continuous eH.symm.continuous
  let : CompleteSpace V.carrier := V.closed.completeSpace_coe
  let j := (V.chartFiniteInclusion hχP htemp.1).comp fV
  have hj : ∃ x : M, j x ≠ 0 := by
    refine ⟨x₀, fun hz => hVx ?_⟩
    have hz' : fV x₀ = 0 := V.chartFiniteInclusion_injective hχP htemp.1
      (hz.trans (V.chartFiniteInclusion hχP htemp.1).map_zero.symm)
    exact congrArg Subtype.val hz'
  refine ⟨htemp.1, V.hasLpCoefficients_of_chartAction hχP htemp.1 hV.2.1 μ 2 fun x y => ?_⟩
  apply (V.memLp_reindexedChartAction_iff e η 2 x y).mp
  refine memLp_two_of_harrisUnitaryTempered (V.reindexedChartAction e) j π ν
    (V.continuous_reindexedChartAction e) (V.isTopologicallyIrreducible_reindexedChartAction e hV)
    (V.reindexedChartAction_unitary e htemp.1)
    (V.differentiates_reindexedChartAction_of_finiteLie e hχP htemp.1 fV πM hfVL)
    (V.chartFiniteMap_isFiniteVector e hχP htemp.1 fV) (fun k z => ?_) hj
    (fun p hp u v hu hv => ?_) hgap x y
  · refine ⟨ρM ((harrisNormOnePairInclusion D₁ C₁).groupHom (eK.symm k)) z, ?_⟩
    exact V.chartFiniteMap_reindexedCompact e hχP htemp.1 fV ρM hfVK k z
  · apply (V.memLp_reindexedChartAction_iff e η (ENNReal.ofReal p) u v).mpr
    exact V.memLp_chartAction_of_hasLpCoefficients hχP μ (ENNReal.ofReal p) (htemp.2 p hp)
      u v ((V.isFiniteVector_reindexedChartAction_iff e u).mp hu)
      ((V.isFiniteVector_reindexedChartAction_iff e v).mp hv)

end RankOne

variable (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The given coefficient infinitesimal character supplies the split spectral gap
that turns temperedness into square integrability on the norm-one section. -/
theorem harrisTemperedCohomologicalDiscreteSeries [FiniteDimensional L W] :
    HarrisTemperedCohomologicalDiscreteSeriesStatement.{u,v,w,a,h} D C ρ := by
  obtain ⟨r, hr⟩ : ∃ r : ℕ, n = r + 2 := ⟨n - 2, by have := C.rank_gt_one; omega⟩
  subst n
  exact harrisTemperedCohomologicalDiscreteSeries_rankOne D C ρ

end Langlands.Shimura.KottwitzReal
