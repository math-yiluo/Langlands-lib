import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Shimura.PEL.HarrisKottwitzNormOneAction
import Langlands.Shimura.PEL.HarrisKottwitzNormOneChart
import Langlands.Shimura.Unitary.HarrisUnitaryPlaceReindex

/-! # Transport of unitary actions to the real similitude group -/

noncomputable section

open NumberField Algebra MeasureTheory MeasureTheory.Measure
open Langlands.Archimedean
open scoped Classical InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

universe u v w j h

section Chart

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

variable {J : Type j} (e : (E →+* ℝ) ≃ J)

local notation "U" => HarrisUnitaryGroup n J (e C.distinguished)

/-- The norm-one matrix chart with the real places indexed by `J`. -/
def harrisReindexedNormOneChart
    (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ)) : G₁ ≃ₜ* U :=
  let chart : G₁ ≃ₜ* HarrisUnitaryGroup n (E →+* ℝ) C.distinguished :=
    harrisNormOneChart D C hpos
  chart.trans (harrisUnitaryPlaceReindex (n := n) (d := C.distinguished) e)

end Chart

section ActionTransport

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)
  {U : Type j} [Group U] [TopologicalSpace U] {V : Type h} [NormedAddCommGroup V]

local notation "G" => σ.Points ℝ
local notation "G₁" => ↥(normOne σ)

/-- Pull back an action along a norm-one group chart and let the positive split centre
act by `χ`. -/
def transportNormOneAction [NormedSpace ℂ V] (η : G₁ ≃ₜ* U)
    (χ : Subgroup.center G →* ℂˣ) (π : U →* (V →L[ℂ] V)) : G →* (V →L[ℂ] V) :=
  extendNormOneAction σ χ (π.comp η.toMonoidHom)

section Action

variable [NormedSpace ℂ V]

@[simp] theorem transportNormOneAction_apply_normOne
    (η : G₁ ≃ₜ* U) (χ : Subgroup.center G →* ℂˣ) (π : U →* (V →L[ℂ] V)) (g : G₁) :
    transportNormOneAction σ η χ π g.val = π (η g) :=
  extendNormOneAction_apply_normOne σ χ (π.comp η.toMonoidHom) g

theorem isContinuousRepresentation_transportNormOneAction [Module.Finite ℚ A]
    (η : G₁ ≃ₜ* U) (χ : Subgroup.center G →* ℂˣ) (π : U →* (V →L[ℂ] V))
    (hχ : Continuous χ) (hπ : IsContinuousRepresentation π) :
    IsContinuousRepresentation (transportNormOneAction σ η χ π) := by
  have h : IsContinuousRepresentation (π.comp η.toMonoidHom) :=
    hπ.comp ((η.continuous.comp continuous_fst).prodMk continuous_snd)
  exact isContinuousRepresentation_extendNormOneAction σ hχ h

theorem isTopologicallyIrreducible_transportNormOneAction_iff
    (η : G₁ ≃ₜ* U) (χ : Subgroup.center G →* ℂˣ) (π : U →* (V →L[ℂ] V)) :
    IsTopologicallyIrreducible (transportNormOneAction σ η χ π) ↔
      IsTopologicallyIrreducible π := by
  change IsTopologicallyIrreducible (extendNormOneAction σ χ (π.comp η.toMonoidHom)) ↔ _
  rw [isTopologicallyIrreducible_extendNormOneAction_iff]
  constructor
  · intro hirr
    exact ⟨hirr.1, fun W hW hstable => hirr.2 W hW (fun g => hstable (η g))⟩
  · intro hirr
    refine ⟨hirr.1, fun W hW hstable => hirr.2 W hW ?_⟩
    intro g x hx
    obtain ⟨a, rfl⟩ := η.surjective g
    exact hstable a x hx

theorem hasCentralCharacter_transportNormOneAction_iff
    (η : G₁ ≃ₜ* U) (χ : Subgroup.center G →* ℂˣ) (π : U →* (V →L[ℂ] V)) :
    HasCentralCharacter σ
      (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp
        (transportNormOneAction σ η χ π)) χ ↔
      ∀ (z : Subgroup.center G) (hz : z.val ∈ normOne σ) (x : V),
        π (η (Subtype.mk z.val hz : G₁)) x = (χ z : ℂ) • x :=
  hasCentralCharacter_extendNormOneAction_iff σ χ (π.comp η.toMonoidHom)

end Action

section InnerProduct

variable [InnerProductSpace ℂ V]

theorem inner_transportNormOneAction
    (η : G₁ ≃ₜ* U) (χ : Subgroup.center G →* ℂˣ) (π : U →* (V →L[ℂ] V))
    (hπ : ∀ (g : U) (x y : V), ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (g : G₁) (x y : V) :
    ⟪transportNormOneAction σ η χ π g.val x,
      transportNormOneAction σ η χ π g.val y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [transportNormOneAction_apply_normOne σ η χ π g]
  exact hπ _ _ _

variable [Module.Finite ℚ A] [IsTopologicalGroup U] [MeasurableSpace U] [BorelSpace U]

/-- Square-integrability for two-sided Haar measures on the chart group
transports to square-integrability on the norm-one group. -/
theorem memLp_transportNormOneAction_coeff
    (η : G₁ ≃ₜ* U) (χ : Subgroup.center G →* ℂˣ) (π : U →* (V →L[ℂ] V))
    (hπ : ∀ (ν : Measure U) [IsHaarMeasure ν] [IsMulRightInvariant ν] [SFinite ν],
      ∀ x y : V, MemLp (fun g : U => ⟪x, π g y⟫_ℂ) 2 ν)
    (μ : Measure G₁) [IsHaarMeasure μ] [IsMulRightInvariant μ] [SigmaFinite μ] (x y : V) :
    MemLp (fun g : G₁ => ⟪x, transportNormOneAction σ η χ π g.val y⟫_ℂ) 2 μ := by
  let ν := μ.map η
  let f := η.toHomeomorph.toMeasurableEquiv
  let : IsHaarMeasure ν := η.isHaarMeasure_map μ
  let : IsMulRightInvariant ν := Langlands.QuotientIntegration.isMulRightInvariant_map η μ
  let : SigmaFinite ν := f.sigmaFinite_map
  have h := (f.memLp_map_measure_iff).mp (hπ ν x y)
  change MemLp (fun g : G₁ => ⟪x, π (η g) y⟫_ℂ) 2 μ at h
  simpa only [transportNormOneAction_apply_normOne] using h

end InnerProduct

end ActionTransport

end Langlands.Shimura.KottwitzReal
