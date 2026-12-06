import Langlands.Shimura.PEL.HarrisKottwitzNormOneTransport
import Langlands.Shimura.PEL.HarrisKottwitzNormOneHilbert

/-! # Compact transport for the Harris norm-one chart -/

noncomputable section

open NumberField Algebra
open Langlands.Archimedean
open scoped Classical Matrix

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

universe u v w j h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {J : Type j} (e : (E →+* ℝ) ≃ J)

local notation "I" => E →+* ℝ
local notation "d" => C.distinguished
local notation "σ" => D.rationalInvolution
local notation "σm" => harrisArchimedeanInvolution n I d
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K" => D.archimedeanCentralizer C
local notation "Kc" => harrisUnitaryCompact n I d
local notation "U" => HarrisUnitaryGroup n J (e d)
local notation "Ku" => harrisUnitaryCompact n J (e d)
local notation "κ" => D.archimedeanCentralizerChartEquiv C
local notation "chart" => harrisRealChartHomeomorph D C
local notation "er" => @harrisUnitaryCompactPlaceReindex n I J _ _ d e

/-- The unitary coordinate of the stabilizer, with the places relabeled by `e`. -/
def harrisReindexedCompactProjection (hn : 0 < n) : K →* Ku :=
  (er).toMonoidHom.comp (harrisCompactProjection D C hn)

private def harrisReindexedCompactSection : Ku →* K :=
  (κ).symm.toMonoidHom.comp
    ((harrisUnitaryCompactInclusion n I d).comp (er).symm.toMonoidHom)

private theorem continuous_harrisReindexedCompactSection :
    Continuous (harrisReindexedCompactSection D C e) := by
  apply continuous_induced_rng.mpr
  change Continuous fun k : Ku => (chart).symm ((σm).unitaryInclusion ((er).symm k).val)
  exact (chart).symm.continuous.comp
    (continuous_unitaryInclusion.comp (continuous_subtype_val.comp (er).symm.continuous))

private theorem harrisReindexedCompactProjection_section (hn : 0 < n) (k : Ku) :
    harrisReindexedCompactProjection D C e hn (harrisReindexedCompactSection D C e k) = k := by
  change (er) (harrisKInfinityUnitaryProjection n I d hn
    ((κ) ((κ).symm (harrisUnitaryCompactInclusion n I d ((er).symm k))))) = k
  rw [MulEquiv.apply_symm_apply, harrisKInfinityUnitaryProjection_compactInclusion,
    ContinuousMulEquiv.apply_symm_apply]

private theorem harrisReindexedCompactSection_mem_normOne (k : Ku) :
    (harrisReindexedCompactSection D C e k).val ∈ normOne σ := by
  let u := ((er).symm k).val
  change (multiplier σ ((chart).symm ((σm).unitaryInclusion u))) ^ 2 = 1
  rw [← harrisRealChart_multiplier D C, ContinuousMulEquiv.apply_symm_apply]
  change (1 : ℝˣ) ^ 2 = 1
  exact one_pow 2

theorem surjective_harrisReindexedCompactProjection (hn : 0 < n) :
    Function.Surjective (harrisReindexedCompactProjection D C e hn) :=
  fun k => ⟨harrisReindexedCompactSection D C e k,
    harrisReindexedCompactProjection_section D C e hn k⟩

private theorem harrisRealChart_scalarPoint (r : ℝˣ) :
    (chart) (scalarPoint σ r) = harrisSplitCentralScalar n I d r := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    exact (D.realMatrixEquiv C).commutes (r : ℝ)
  · rfl

/-- Projecting the stabilizer to unitary matrices gives the chart of its normalized point. -/
theorem harrisReindexedCompactProjection_val (hn : 0 < n)
    (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ)) (k : K) :
    (harrisReindexedCompactProjection D C e hn k).val =
      harrisReindexedNormOneChart D C e hpos (normalized σ k.val) := by
  change harrisUnitaryPlaceReindex e (harrisCompactProjection D C hn k).val =
    harrisUnitaryPlaceReindex e (harrisNormOneChart D C hpos (normalized σ k.val))
  congr 1
  apply (σm).unitaryInclusion_injective
  rw [harrisNormOneChart_apply D C]
  change (σm).unitaryInclusion (harrisKInfinityUnitaryProjection n I d hn ((κ) k)).val = _
  rw [harrisKInfinityUnitaryProjection_inclusion]
  change (harrisSplitCentralScalar n I d (harrisCompactScalar D C k).val)⁻¹ * (chart) k.val =
    (chart) ((scalarPoint σ (scale σ k.val))⁻¹ * k.val)
  rw [harrisCompactScalar_val, _root_.map_mul, map_inv, harrisRealChart_scalarPoint]

section Action

variable {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]

local notation "η[" hp "]" => harrisReindexedNormOneChart D C e hp
local notation "R[" hp ", " ch ", " pi "]" => transportNormOneAction σ (η[hp]) ch pi
local notation "p[" h "]" => harrisReindexedCompactProjection D C e h

/-- The transported action on the stabilizer is the unitary compact action with its
positive scalar twist. -/
theorem transportNormOneAction_apply_compact
    (hn : 0 < n) (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ))
    (χ : Subgroup.center G →* ℂˣ) (π : U →* (V →L[ℂ] V)) (k : K) :
    R[hpos, χ, π] k.val =
      (χ (scalarCentral σ (harrisCompactScalar D C k).val) : ℂ) • π (p[hn] k).val := by
  rw [transportNormOneAction, extendNormOneAction_apply,
    harrisReindexedCompactProjection_val D C e hn hpos]
  change (χ (scalarCentral σ (scale σ k.val)) : ℂ) • π (η[hpos] (normalized σ k.val)) =
    (χ (scalarCentral σ (harrisCompactScalar D C k).val) : ℂ) • π (η[hpos] (normalized σ k.val))
  rw [harrisCompactScalar_val]

private theorem transportNormOneAction_apply_compactSection
    (hn : 0 < n) (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ))
    (χ : Subgroup.center G →* ℂˣ) (π : U →* (V →L[ℂ] V)) (k : Ku) :
    R[hpos, χ, π] (harrisReindexedCompactSection D C e k).val = π k.val := by
  let g : G₁ := ⟨(harrisReindexedCompactSection D C e k).val,
    harrisReindexedCompactSection_mem_normOne D C e k⟩
  change R[hpos, χ, π] g.val = π k.val
  rw [transportNormOneAction_apply_normOne]
  have he := harrisReindexedCompactProjection_val D C e hn hpos
    (harrisReindexedCompactSection D C e k)
  change (p[hn] (harrisReindexedCompactSection D C e k)).val = η[hpos] (normalized σ g.val) at he
  have hg : normalized σ g.val = g := by
    apply Subtype.ext
    change (scalarPoint σ (scale σ g.val))⁻¹ * g.val = g.val
    rw [scale_normOne, _root_.map_one, inv_one, one_mul]
  rw [harrisReindexedCompactProjection_section, hg] at he
  rw [← he]

/-- Normalizing the stabilizer does not change the span of the orbit of a vector. -/
theorem orbitSpan_transportNormOneAction
    (hn : 0 < n) (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ))
    (χ : Subgroup.center G →* ℂˣ) (π : U →* (V →L[ℂ] V)) (v : V) :
    FiniteVectors.orbitSpan ((linearRepresentation R[hpos, χ, π]).comp (K).subtype) v =
      FiniteVectors.orbitSpan ((linearRepresentation π).comp (Ku).subtype) v := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨k, rfl⟩
    change R[hpos, χ, π] k.val v ∈ _
    rw [transportNormOneAction_apply_compact D C e hn hpos χ π]
    exact Submodule.smul_mem _ _ (FiniteVectors.action_mem_orbitSpan _ (p[hn] k) v)
  · rintro _ ⟨k, rfl⟩
    have he := transportNormOneAction_apply_compactSection D C e hn hpos χ π k
    change π k.val v ∈ _
    rw [← he]
    exact FiniteVectors.action_mem_orbitSpan _ (harrisReindexedCompactSection D C e k) v

theorem kFiniteVectors_transportNormOneAction
    (hn : 0 < n) (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ))
    (χ : Subgroup.center G →* ℂˣ) (π : U →* (V →L[ℂ] V)) :
    kFiniteVectors (linearRepresentation R[hpos, χ, π]) K =
      kFiniteVectors (linearRepresentation π) Ku := by
  ext v
  change Module.Finite ℂ (FiniteVectors.orbitSpan
    ((linearRepresentation R[hpos, χ, π]).comp (K).subtype) v) ↔
    Module.Finite ℂ (FiniteVectors.orbitSpan ((linearRepresentation π).comp (Ku).subtype) v)
  rw [orbitSpan_transportNormOneAction D C e hn hpos χ π]

/-- A compact intertwiner restricts to an intertwiner for the unitary compact subgroup. -/
theorem isAdmissible_transportNormOneAction
    (hn : 0 < n) (hpos : ∀ g : G₁, 0 < (multiplier σ g.val : ℝ))
    (χ : Subgroup.center G →* ℂˣ) (π : U →* (V →L[ℂ] V))
    (hπ : Langlands.Archimedean.IsAdmissible π Ku) :
    Langlands.Archimedean.IsAdmissible R[hpos, χ, π] K := by
  intro m τ hτ
  let s := harrisReindexedCompactSection D C e
  let τu := τ.comp s
  have : FiniteDimensional ℂ (intertwiners π Ku m τu) :=
    hπ m τu (hτ.comp (continuous_harrisReindexedCompactSection D C e))
  have hle : intertwiners R[hpos, χ, π] K m τ ≤ intertwiners π Ku m τu := by
    intro T hT k x
    change T (τ (s k) *ᵥ x) = π k.val (T x)
    rw [← transportNormOneAction_apply_compactSection D C e hn hpos χ π k]
    exact hT (s k) x
  exact Submodule.finiteDimensional_of_le hle

end Action

end Langlands.Shimura.KottwitzReal
