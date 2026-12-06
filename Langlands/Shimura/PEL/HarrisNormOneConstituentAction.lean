import Langlands.Shimura.PEL.HarrisGKDeterminationCompact
import Langlands.Shimura.PEL.HarrisNormOneConstituentFinitePart
import Langlands.Shimura.PEL.HarrisNormOneGroupChart
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The Hilbert action on a Harris multiplier-one constituent -/

noncomputable section

open Algebra NumberField MeasureTheory
open Langlands.Analysis Langlands.Archimedean Langlands.FiniteVectors
open scoped Classical ENNReal InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.KottwitzReal.RealRepresentation.NormOneUnitarySubspace

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}
  {P : RealRepresentation.{u,v,w,h} D C} (V : P.NormOneUnitarySubspace)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "U" => normOneUnitary σ
local notation "H" => HarrisUnitaryGroup n (E →+* ℝ) C.distinguished
local notation "Kc" => harrisUnitaryCompact n (E →+* ℝ) C.distinguished
local notation "K₀" => harrisCompactFactor D C
local notation "e" => D.harrisNormOneGroupChart C

/-- The unitary matrix group acts on the constituent through the inverse real group chart. -/
def chartAction : H →* (V.carrier →L[ℂ] V.carrier) where
  toFun g := (P.normOneUnitaryAction ((e).symm g)).restrict (V.invariant ((e).symm g))
  map_one' := by
    ext x
    change P.normOneUnitaryAction ((e).symm 1) x.val = x.val
    rw [map_one, map_one, one_apply_eq_self]
  map_mul' g h := by
    ext x
    change P.normOneUnitaryAction ((e).symm (g * h)) x.val =
      P.normOneUnitaryAction ((e).symm g) (P.normOneUnitaryAction ((e).symm h) x.val)
    rw [map_mul, map_mul, mul_apply_eq_comp]

theorem chartAction_coe (g : H) (x : V.carrier) :
    (V.chartAction g x : P.Space) = P.normOneUnitaryAction ((e).symm g) x.val :=
  rfl

theorem continuous_chartAction : IsContinuousRepresentation V.chartAction := by
  apply continuous_induced_rng.mpr
  change Continuous (fun p : H × V.carrier => P.action ((e).symm p.1).val.val p.2.val)
  exact P.continuous_action.comp
    ((continuous_subtype_val.comp (continuous_subtype_val.comp
      ((e).symm.continuous.comp continuous_fst))).prodMk (continuous_subtype_val.comp continuous_snd))

theorem chartAction_unitary (hP : P.IsUnitaryOnNormOne) (g : H) (x y : V.carrier) :
    ⟪V.chartAction g x, V.chartAction g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  hP ((e).symm g).val x.val y.val

theorem isTopologicallyIrreducible_chartAction
    (hV : IsIrreducibleSubrepresentation
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp P.normOneUnitaryAction) V.carrier) :
    IsTopologicallyIrreducible V.chartAction := by
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hV.2.1, ?_⟩
  intro W hW hstable
  let W' := W.map V.carrier.subtype
  have hle : W' ≤ V.carrier := by
    rintro _ ⟨y, _, rfl⟩
    exact y.property
  have hc : IsClosed (W' : Set P.Space) :=
    V.closed.isClosedEmbedding_subtypeVal.isClosedMap _ hW
  have hi : ∀ g : U, ∀ x ∈ W', P.normOneUnitaryAction g x ∈ W' := by
    rintro g _ ⟨y, hy, rfl⟩
    refine ⟨V.chartAction (e g) y, hstable (e g) y hy, ?_⟩
    change (V.chartAction (e g) y : P.Space) = P.normOneUnitaryAction g y.val
    rw [V.chartAction_coe, (e).symm_apply_apply]
  have hm := Submodule.map_injective_of_injective V.carrier.subtype_injective
  rcases hV.2.2.2 W' hle hc hi with he | he
  · exact Or.inl (hm (he.trans (Submodule.map_bot V.carrier.subtype).symm))
  · exact Or.inr (hm (he.trans (Submodule.map_subtype_top V.carrier).symm))

private theorem chartAction_compact_coe (k : Kc) (x : V.carrier) :
    (V.chartAction k.val x : P.Space) = P.action (D.harrisNormOneCompactChart C k).val x.val := by
  change P.action ((e).symm k.val).val.val x.val = _
  rw [D.harrisNormOneGroupChart_symm_compact, D.harrisNormOneCompactChart_val]

/-- Finiteness for the compact group of the unitary matrix chart is exactly original
Harris compact finiteness for vectors belonging to the constituent. -/
theorem isFiniteVector_chartAction_iff
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacter σ P.linearAction χ) (x : V.carrier) :
    IsFiniteVector (normCompactRepresentation Kc V.chartAction) x ↔
      x.val ∈ P.finitePart.toSubmodule := by
  rw [← isFiniteVector_harrisCompactFactor_iff P hχ]
  let ρ := normCompactRepresentation Kc V.chartAction
  let ρ₀ := normCompactRepresentation K₀ P.action
  have hs : (orbitSpan ρ x).map V.carrier.subtype = orbitSpan ρ₀ x.val := by
    unfold orbitSpan
    rw [Submodule.map_span, ← Set.range_comp]
    apply congrArg (Submodule.span ℂ)
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨D.harrisNormOneCompactChart C k, (V.chartAction_compact_coe k x).symm⟩
    · rintro ⟨k, rfl⟩
      obtain ⟨l, rfl⟩ := (D.harrisNormOneCompactChart C).surjective k
      exact ⟨l, V.chartAction_compact_coe l x⟩
  change Module.Finite ℂ (orbitSpan ρ x) ↔ Module.Finite ℂ (orbitSpan ρ₀ x.val)
  rw [← hs]
  let i := Submodule.equivMapOfInjective V.carrier.subtype V.carrier.subtype_injective (orbitSpan ρ x)
  exact ⟨fun hf => Module.Finite.equiv i, fun hf => Module.Finite.equiv i.symm⟩

local instance : MeasurableSpace H := borel H
local instance : BorelSpace H := ⟨rfl⟩

/-- Pushing the Haar measure of the open subgroup through the unitary chart gives
a Haar measure on the unitary matrix group. -/
theorem isHaarMeasure_chart (μ : Measure G₁) [μ.IsHaarMeasure] :
    (Measure.map e (μ.comap (U).subtype)).IsHaarMeasure := by
  let : Module.Finite ℚ A := D.finite_rat
  let := isHaarMeasure_comap_normOneUnitary σ μ
  exact (e).toMulEquiv.isHaarMeasure_map _ (e).continuous (e).symm.continuous

private theorem memLp_chartAction_iff (ν : Measure U) (p : ℝ≥0∞) (x y : V.carrier) :
    MemLp (fun g : H => ⟪x, V.chartAction g y⟫_ℂ) p (Measure.map e ν) ↔
      MemLp (fun g : U => ⟪x.val, P.normOneUnitaryAction g y.val⟫_ℂ) p ν := by
  let f : H → ℂ := fun g => ⟪x, V.chartAction g y⟫_ℂ
  have hf : f ∘ (e).toHomeomorph = fun g : U => ⟪x.val, P.normOneUnitaryAction g y.val⟫_ℂ := by
    funext g
    change ⟪x.val, (V.chartAction (e g) y : P.Space)⟫_ℂ = _
    rw [V.chartAction_coe, (e).symm_apply_apply]
  rw [← hf]
  exact (e).toHomeomorph.isClosedEmbedding.measurableEmbedding.memLp_map_measure_iff

/-- The constituent's compact-finite coefficients inherit the original `Lᵖ` bound
with respect to Haar measure transported to the unitary matrix chart. -/
theorem memLp_chartAction_of_hasLpCoefficients
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacter σ P.linearAction χ)
    (μ : Measure G₁) (p : ℝ≥0∞) (hp : P.HasLpCoefficients μ p)
    (x y : V.carrier) (hx : IsFiniteVector (normCompactRepresentation Kc V.chartAction) x)
    (hy : IsFiniteVector (normCompactRepresentation Kc V.chartAction) y) :
    MemLp (fun g : H => ⟪x, V.chartAction g y⟫_ℂ) p (Measure.map e (μ.comap (U).subtype)) := by
  apply (V.memLp_chartAction_iff _ p x y).mpr
  have hx' := (V.isFiniteVector_chartAction_iff hχ x).mp hx
  have hy' := (V.isFiniteVector_chartAction_iff hχ y).mp hy
  exact (memLp_comap_normOneUnitary_iff σ μ).mpr
    ((hp ⟨x.val, hx'⟩ ⟨y.val, hy'⟩).mono_measure Measure.restrict_le_self)

/-- A bound for all Hilbert coefficients on the chart with the transported Haar
measure gives the original `Lᵖ` bound on compact-finite coefficients. -/
theorem hasLpCoefficients_of_chartAction
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacter σ P.linearAction χ)
    (hP : P.IsUnitaryOnNormOne) (hV : V.carrier ≠ ⊥)
    (μ : Measure G₁) [μ.IsHaarMeasure] (p : ℝ≥0∞)
    (hp : ∀ x y : V.carrier,
      MemLp (fun g : H => ⟪x, V.chartAction g y⟫_ℂ) p
        (Measure.map e (μ.comap (U).subtype))) :
    P.HasLpCoefficients μ p := by
  let : Module.Finite ℚ A := D.finite_rat
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : LocallyCompactSpace U :=
    (isOpen_normOneUnitary σ).isOpenEmbedding_subtypeVal.locallyCompactSpace
  let ν : Measure U := μ.comap (U).subtype
  let : ν.IsHaarMeasure := isHaarMeasure_comap_normOneUnitary σ μ
  apply P.hasLpCoefficients_of_normOneUnitary_submodule hχ hP μ p V.carrier V.closed hV V.invariant
  intro η hη x y
  have h : MemLp (fun g : U => ⟪x.val, P.normOneUnitaryAction g y.val⟫_ℂ) p ν :=
    (V.memLp_chartAction_iff ν p x y).mp (hp x y)
  rw [Measure.isMulLeftInvariant_eq_smul η ν]
  exact h.smul_measure_nnreal

end Langlands.Shimura.KottwitzReal.RealRepresentation.NormOneUnitarySubspace
