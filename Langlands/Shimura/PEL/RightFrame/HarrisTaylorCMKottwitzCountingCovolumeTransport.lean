import Langlands.Global.SimilitudeRationalSlice
import Langlands.Shimura.PEL.HarrisKottwitzRegularGeometricSide

/-! # Counting covolume under rational centralizer transport -/

noncomputable section

open NumberField MeasureTheory
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration
open Langlands.Shimura.AlgebraInvolution Langlands.TraceFormula

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "σ" => D.rationalInvolution
local notation "τ" γ:max => (σ).similitudeCentralizerInvolution γ

/-- The counting-normalized covolumes agree when the ambient measures are
identified by rational centralizer transport. -/
abbrev TransportedCountingCovolumeStatement : Prop :=
  ∀ {γ η : (σ).similitudes} (e : RegularCentralizerTransport D γ η)
    (μ : Measure (τ γ).SlicePoints)
    (ν : Measure (LeftQuotient (τ γ).rationalSliceSubgroup))
    (ν' : Measure (LeftQuotient (rationalCentralizer σ η))),
    IsCompatible (τ γ).rationalSliceSubgroup μ Measure.count ν →
    IsCompatible (rationalCentralizer σ η) (μ.map e.adelicEquiv) Measure.count ν' →
    ν Set.univ = ν' Set.univ

theorem transportedCountingCovolume : TransportedCountingCovolumeStatement D := by
  intro γ η e μ ν ν' hν hν'
  let : IsSimpleRing A := D.simple
  let f := e.adelicEquiv
  let Λ := (τ γ).rationalSliceSubgroup
  let Λ' := rationalCentralizer σ η
  let a := (σ).similitudeCentralizerConj γ η e.conjugator e.conjugates
  let g := similitudeAdelicSliceEquiv (τ γ) (τ η) a e.intertwines
  have hf : Λ.map f.toMonoidHom = Λ' := by
    change Λ.map ((centralizerSliceProductEquiv σ η).toMonoidHom.comp g.toMonoidHom) = Λ'
    rw [← Subgroup.map_map, similitudeAdelicSliceEquiv_map_rational,
      centralizerSliceProductEquiv_map_rational]
  have hf' : Λ'.map f.symm.toMonoidHom = Λ := by
    rw [← hf, Subgroup.map_map,
      show f.symm.toMonoidHom.comp f.toMonoidHom = MonoidHom.id _ from
        MonoidHom.ext f.symm_apply_apply, Subgroup.map_id]
  let q := LeftCosetSpace.congrHomeomorph Λ' Λ f.symm hf'
  have hmap : (μ.map f).map f.symm = μ := by
    have hm : Measurable (f : (τ γ).SlicePoints → centralizer σ η) := f.continuous.measurable
    have hm' : Measurable (f.symm : centralizer σ η → (τ γ).SlicePoints) :=
      f.symm.continuous.measurable
    rw [Measure.map_map hm' hm,
      show (f.symm : _ → _) ∘ f = id from funext f.symm_apply_apply, Measure.map_id]
  change IsCompatible Λ' (μ.map f) Measure.count ν' at hν'
  have hcomp := isCompatible_map_count f.symm hf' (μ.map f) ν' hν'
  rw [hmap] at hcomp
  let : LocallyCompactSpace (τ γ).SlicePoints := (τ γ).slicePoints_locallyCompactSpace
  let : DiscreteTopology Λ :=
    SetLike.isDiscrete_iff_discreteTopology.mp (τ γ).isDiscrete_rationalSliceSubgroup
  let : IsFiniteMeasureOnCompacts (Measure.count : Measure Λ) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  let : (Measure.count : Measure Λ).IsOpenPosMeasure :=
    ⟨fun _ _ h => Measure.count_ne_zero h⟩
  change IsCompatible Λ μ Measure.count (ν'.map q) at hcomp
  rw [hν.unique (τ γ).isClosed_rationalSliceSubgroup hcomp,
    Measure.map_apply q.continuous.measurable MeasurableSet.univ, Set.preimage_univ]

end Langlands.Shimura.KottwitzGlobal
