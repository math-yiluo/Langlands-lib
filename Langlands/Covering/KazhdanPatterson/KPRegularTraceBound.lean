import Langlands.Covering.KazhdanPatterson.KPRegularFibre
import Langlands.Covering.KazhdanPatterson.KPCharacterBound
import Langlands.BaseChange.GeneralLinearInverseDiscriminantLocalIntegrability

/-! # Discriminant bounds uniform in the regular test cutoff -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis JacquetLanglands Filter
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D : LocalSplitData (projection σ))

local notation "E" => σ.Extension
local notation "B" => GeneralLinear r F

/-- The nonnegative test integral appearing in the uniform character estimate. -/
def kpDiscriminantTestMass [TopologicalSpace E] [MeasurableSpace E]
    (μ : Measure E) (f : SchwartzBruhat E) : ℝ :=
  ∫ x, ‖f x‖ * (kpWeylDiscriminantFactor (projection σ x))⁻¹ ∂μ

/-- A trace admits a locally integrable density with normalized values bounded by
`C` on the regular part of the test support. -/
def KPTraceBound [TopologicalSpace E] [MeasurableSpace E]
    (μ : Measure E) (χ : Distribution E) (f : SchwartzBruhat E) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∃ Θ : E → ℂ, LocallyIntegrable Θ μ ∧
    (∀ g : SchwartzBruhat E, χ g = ∫ x, g x * Θ x ∂μ) ∧
    ∀ x, f x ≠ 0 → IsRegularSemisimple (projection σ x) →
      kpWeylDiscriminantFactor (projection σ x) * ‖Θ x‖ ≤ C

omit [CharZero F] in
theorem kpDiscriminantTestMass_nonneg [TopologicalSpace E] [MeasurableSpace E]
    (μ : Measure E) (f : SchwartzBruhat E) : 0 ≤ kpDiscriminantTestMass σ μ f :=
  integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (inv_nonneg.mpr (Real.sqrt_nonneg _))

theorem kpDiscriminantTestMass_integrable (hn : (n : F) ≠ 0) :
    letI := D.topology
    letI : MeasurableSpace E := borel _
    ∀ (μ : Measure E) [μ.IsHaarMeasure] (f : SchwartzBruhat E),
      Integrable (fun x => ‖f x‖ * (kpWeylDiscriminantFactor (projection σ x))⁻¹) μ := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  let : MeasurableSpace E := borel _
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace B := borel _
  have : BorelSpace B := ⟨rfl⟩
  intro μ _ f
  have hp := D.continuous_projection.measurable
  have : (μ.map (projection σ)).IsHaarMeasure := Measure.isHaarMeasure_map μ (projection σ)
    D.continuous_projection (projection_surjective σ)
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_projection σ D hn)).2
  have hi : LocallyIntegrable (fun g => (kpWeylDiscriminantFactor g)⁻¹) (μ.map (projection σ)) :=
    BaseChange.generalLinearInverseDiscriminantLocalIntegrability F r _
  have hc := f.hasCompactSupport.image D.continuous_projection
  have hk := (integrable_indicator_iff hc.measurableSet).mpr (hi.integrableOn_isCompact hc)
  have hk' := (integrable_map_measure hk.aestronglyMeasurable hp.aemeasurable).mp hk
  refine (hk'.locallyIntegrable.integrable_smul_left_of_hasCompactSupport
    f.continuous.norm f.hasCompactSupport.norm).congr (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, Function.comp_apply]
  by_cases hx : f x = 0
  · simp [hx]
  rw [Set.indicator_of_mem (Set.mem_image_of_mem _ (subset_tsupport _ hx))]

/-- The same bound works on every test dominated pointwise in norm by `f`. -/
theorem KPTraceBound.norm_le (hn : (n : F) ≠ 0) :
    letI := D.topology
    letI : MeasurableSpace E := borel _
    ∀ (μ : Measure E) [μ.IsHaarMeasure] (χ : Distribution E) (f : SchwartzBruhat E) (C : ℝ),
      KPTraceBound σ μ χ f C → ∀ g : SchwartzBruhat E, (∀ x, ‖g x‖ ≤ ‖f x‖) →
        ‖χ g‖ ≤ kpDiscriminantTestMass σ μ f * C := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := D.t2Space
  let : MeasurableSpace E := borel _
  have : BorelSpace E := ⟨rfl⟩
  intro μ _ χ f C h g hg
  obtain ⟨hC, Θ, hi, he, hb⟩ := h
  have hi' : Integrable (fun x => g x * Θ x) μ :=
    hi.integrable_smul_left_of_hasCompactSupport g.continuous g.hasCompactSupport
  rw [he, kpDiscriminantTestMass, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono_ae hi'.norm ((kpDiscriminantTestMass_integrable σ D hn μ f).mul_const C) ?_)
  filter_upwards [ae_regularSemisimple_projection σ D hn μ] with x hx
  rw [norm_mul, mul_assoc]
  refine (mul_le_mul_of_nonneg_right (hg x) (norm_nonneg _)).trans ?_
  by_cases hfx : f x = 0
  · simp [hfx]
  exact mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ (kpWeylDiscriminantFactor_pos hx)).mpr
    (hb x hfx hx)) (norm_nonneg _)

theorem KPTraceBound.cutoff (hn : (n : F) ≠ 0) :
    letI := D.topology
    letI : MeasurableSpace E := borel _
    ∀ (μ : Measure E) [μ.IsHaarMeasure] (χ : Distribution E) (f : SchwartzBruhat E) (C : ℝ),
      KPTraceBound σ μ χ f C → ∀ m,
        ‖χ (kpRegularTraceCutoff σ D m f)‖ ≤ kpDiscriminantTestMass σ μ f * C := by
  let := D.topology
  let : MeasurableSpace E := borel _
  intro μ _ χ f C h m
  apply KPTraceBound.norm_le σ D hn μ χ f C h
  intro x
  simp only [kpRegularTraceCutoff, SchwartzBruhat.cutoff_apply, Set.indicator]
  split <;> simp

section FinitePlace

open MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity CompletionPadic
open Langlands.Unramified

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K w))}
  {ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker →* rootsOfUnity n K}
  {v : HeightOneSpectrum (𝓞 K)}

set_option hygiene false in
local notation "L" => (HeightOneSpectrum.adicAbv K v).Completion
set_option hygiene false in
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c hc ρ
set_option hygiene false in
local notation "G" => (T).Extension
variable (hcoeff : ∀ w : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
    (a b : (placeCompletion K w)ˣ), ρ w (typeASteinbergDefect α a b) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)

include hcoeff in
/-- The constant exists for each individual finite-place trace coefficient. -/
theorem KPCharacterOrZero.exists_traceBound (D : LocalSplitData (projection T)) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace L (r + 1)
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (χ : Distribution G), KPCharacterOrZero μ χ →
      ∀ f : SchwartzBruhat G, ∃ C, KPTraceBound T μ χ f C := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace L (r + 1)
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K _).injective
  intro μ hμ χ hχ f
  rcases hχ with rfl | ⟨W, _, _, τ, ht, hir, rfl⟩
  · exact ⟨0, le_rfl, 0, locallyIntegrable_zero, fun g => by simp, fun x _ _ => by simp⟩
  obtain ⟨Θ, hΘ, _, hb⟩ := kpCharacterLocalIntegrability L n
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (kpFinitePlace_natCast_ne_zero v)
    (kpFinitePlace_rootsOfUnity_pow v) (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v)
    (.inr rfl) (r + 1) (Nat.succ_pos r) c (hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff) D W τ ht hir
  obtain ⟨C, hC, hbd⟩ := hasKPCharacterBoundOn_of_isCompact T hb f.hasCompactSupport
  exact ⟨C, hC, Θ, (@hΘ μ hμ).1, (@hΘ μ hμ).2, fun x hx => hbd x (subset_tsupport _ hx)⟩

end FinitePlace

section Fibre

open HarmonicAnalysis.Distribution
open NormalizedTwoCocycle.Extension (inl)
open MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity CompletionPadic
open Langlands.Unramified

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K w))}
  {ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker →* rootsOfUnity n K}
variable (hcoeff : ∀ w : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
    (a b : (placeCompletion K w)ˣ), ρ w (typeASteinbergDefect α a b) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)

variable {ι : Type*} (V : Finset (Global.FinitePlace K))
  (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c hc ρ)))
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

set_option hygiene false in
local notation "L" => fun v : V => (HeightOneSpectrum.adicAbv K v.val).Completion
set_option hygiene false in
local notation "T" => fun v : V => kpFinitePlaceTwistedCocycle hζ v.val c hc ρ
set_option hygiene false in
local notation "G" => fun v : V => (T v).Extension
set_option hygiene false in
local notation "η" => fun v : V => (kpFinitePlaceCoefficientCharacter hζ v.val ε hε).val


include hcoeff in
/-- The only summability required here involves the normalized local character
bounds and weights on the given norm slice. It is independent of the cutoff. -/
theorem kpFibre_hasSum_of_traceBound :
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
    haveI : ∀ v, T2Space (G v) := fun v => (D v).t2Space
    haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
    haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
      have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (L v) (r + 1)
      exact (D v).totallyDisconnectedSpace
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
    haveI : ∀ v, CharZero (L v) := fun _ => charZero_of_injective_algebraMap (algebraMap K _).injective
    ∀ (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
      (χ : ∀ v, Option ι → Distribution (G v)), (∀ v x, KPCharacterOrZero (μ v) (χ v x)) →
      ∀ (d : Option ι → ℝ) (t : ℝ) (a : Option ι → ℂ),
      (∀ g : ∀ v, SchwartzBruhat (G v), (∀ v, g v ∈ kpRegularTestSpace (T v) (D v) (η v)) →
        HasSum (fun i => kpFibreTerm χ d t a g (some i)) (kpFibreTerm χ d t a g none)) →
      ∀ f : ∀ v, SchwartzBruhat (G v), (∀ v, IsAntiGenuine (inl (T v)) (η v) (f v)) →
      ∀ C : V → ι → ℝ,
      (∀ v i, d (some i) = t → KPTraceBound (T v) (μ v) (χ v (some i)) (f v) (C v i)) →
      Summable (fun i => if d (some i) = t then (∏ v, C v i) * ‖a (some i)‖ else 0) →
        HasSum (fun i => kpFibreTerm χ d t a f (some i)) (kpFibreTerm χ d t a f none) := by
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace (L v) (r + 1)
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  have : ∀ v, CharZero (L v) := fun _ => charZero_of_injective_algebraMap (algebraMap K _).injective
  intro μ hμ χ hχ d t a hreg f hf C hC hs
  let M (v : V) := kpDiscriminantTestMass (T v) (μ v) (f v)
  refine kpFibre_hasSum_of_dominated hcoeff V D ε hε μ χ hχ d t a hreg f hf _
    (hs.mul_left (∏ v, M v)) (Eventually.of_forall fun m i => ?_)
  by_cases hi : d (some i) = t
  · simp only [kpFibreTerm, ite_eq_left hi, norm_mul, norm_prod, ← mul_assoc, ← Finset.prod_mul_distrib]
    exact mul_le_mul_of_nonneg_right (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
      (fun v _ => KPTraceBound.cutoff (T v) (D v) (kpFinitePlace_natCast_ne_zero v.val)
        (μ v) (χ v (some i)) (f v) (C v i) (hC v i hi) m)) (norm_nonneg _)
  · simp [kpFibreTerm, hi]

end Fibre

end Langlands.KazhdanPatterson
