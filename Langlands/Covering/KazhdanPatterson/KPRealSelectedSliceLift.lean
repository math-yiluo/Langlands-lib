import Langlands.Covering.KazhdanPatterson.KPRealSelectedContinuationPair
import Langlands.Covering.KazhdanPatterson.KPSelectedSliceSpan
import Langlands.Covering.GenuineBorelRightTranslation
import Langlands.Covering.KazhdanPatterson.KPPlaceSetSplit

/-! # Lifting real selected slices with their rotation law -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory
open Langlands.Archimedean Langlands.Archimedean.RealBlockRotation
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining
open NormalizedTwoCocycle.Extension (inl sectionMap)
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u v
open Langlands.Archimedean.RealBlockFourierFinite
open scoped Real RestrictedProduct

local notation "R" => KPRealRotationCircle
local notation "T" => kpRealRotationTranslate
local notation "orbit" F:max => Submodule.span ℂ (Set.range fun a : R => T a F)

theorem KPRealAngleAmplitude.add {n ε : ℕ} {f g : ℝ → ℂ}
    (hf : KPRealAngleAmplitude n ε f) (hg : KPRealAngleAmplitude n ε g) :
    KPRealAngleAmplitude n ε (f + g) := by
  rcases hf with ⟨hn, he, ⟨D, hD⟩, hp⟩ | ⟨hn, he, F, rfl, hd, hfin, ht⟩ <;>
    rcases hg with ⟨hn', _, ⟨D', hD'⟩, hp'⟩ | ⟨hn', _, G, rfl, hd', hfin', ht'⟩
  · refine Or.inl ⟨hn, he, ⟨max D D', (trigPoly _).add_mem (trigPoly_mono (le_max_left _ _) hD)
      (trigPoly_mono (le_max_right _ _) hD')⟩, fun t => ?_⟩
    simp only [Pi.add_apply, hp, hp', mul_add]
  · omega
  · omega
  · refine Or.inr ⟨hn, he, F + G, rfl, hd.add hd', ?_, ?_⟩
    · apply Submodule.finiteDimensional_of_le (S₂ := orbit F ⊔ orbit G)
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact Submodule.mem_sup.mpr ⟨T a F, Submodule.subset_span (Set.mem_range_self a),
        T a G, Submodule.subset_span (Set.mem_range_self a), rfl⟩
    · change T _ F + T _ G = _
      rw [ht, ht', neg_add]

theorem KPRealAngleAmplitude.smul {n ε : ℕ} {f : ℝ → ℂ}
    (hf : KPRealAngleAmplitude n ε f) (b : ℂ) : KPRealAngleAmplitude n ε (b • f) := by
  rcases hf with ⟨hn, he, ⟨D, hD⟩, hp⟩ | ⟨hn, he, F, rfl, hd, hfin, ht⟩
  · refine Or.inl ⟨hn, he, ⟨D, (trigPoly _).smul_mem _ hD⟩, fun t => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hp, mul_left_comm b]
  · refine Or.inr ⟨hn, he, b • F, rfl, contDiff_const.smul hd, ?_, ?_⟩
    · apply Submodule.finiteDimensional_of_le (S₂ := orbit F)
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact (orbit F).smul_mem b (Submodule.subset_span (Set.mem_range_self a))
    · change b • T _ F = _
      rw [ht, smul_neg]

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  {v₀ : NumberField.InfinitePlace K} (hv : v₀.IsReal)
  (i : Fin (m + 1)) (ε : ℕ)

local notation "r" => (m + 1)
local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "V" => KTheory.NumberFieldPlace K
local notation "v∞" => (Sum.inr v₀ : V)
local notation "E₀" q:max => (D.localCocycle q).Extension
local notation "P" => ArchimedeanPlaceModel.ofIsReal hv
local notation "loc" => D.localEmbedding v∞
local notation "amp" f:max => (∀ k : ℝ → E, Continuous k → k 0 = 1 →
  (∀ a b, k (a + b) = k a * k b) →
  (∀ t, p (k t) = (P).inclusion r (blockRotation r i t)) →
  ∀ g : E, (P).component (p g) ∈ unitaryCompact ℝ r →
    KPRealAngleAmplitude n ε (fun t => f (k t * g)))

/-- The selected real slice span consists of restrictions of smooth induced functions
with the original rotation law at this place. -/
def KPRealSelectedSliceLiftStatement : Prop :=
  ∀ [TopologicalSpace E] [IsTopologicalGroup E] {σ : RationalGL K r →* E}
    (U : UnipotentLiftFamily p σ) (M : Subgroup E) (hM : M ≤ borelPreimage p) (ω : M →* ℂˣ),
  ∀ (S : Finset V) (hvS : v∞ ∈ S) (f : E → ℂ) (φ : (∀ q : S, E₀ q.val) → ℂ)
    (Φ : ∀ q, E₀ q → ℂ),
    f ∈ borelInducedFunctions p U M hM ω → amp f → (∀ q ∉ S, Φ q 1 = 1) →
    (∀ z : D.RestrictedLocalCovers, f (D.coverMap z) =
      φ (fun q => z q.val) * ∏ᶠ q : {q // q ∉ S}, Φ q.val (z q.val)) →
    ∀ ψ ∈ kpSelectedPlaceSliceSpan φ ⟨v∞, hvS⟩,
      ∃ g ∈ borelInducedFunctions p U M hM ω, amp g ∧ g ∘ loc = ψ

set_option maxHeartbeats 650000 in
theorem kpRealSelectedSliceLift : KPRealSelectedSliceLiftStatement D hv i ε := by
  intro top tg σ U M hM ω S hvS f φ Φ hf hamp hΦ hfactor ψ hψ
  let B := borelInducedFunctions p U M hM ω
  let W : Submodule ℂ (E → ℂ) :=
    { carrier := {g | g ∈ B ∧ amp g}
      zero_mem' := by
        refine ⟨B.zero_mem, ?_⟩
        intro k hk hk₀ hkadd hkproj g hg
        change KPRealAngleAmplitude n ε 0
        simpa using (hamp k hk hk₀ hkadd hkproj g hg).smul 0
      add_mem' := by
        intro a b ha hb
        refine ⟨B.add_mem ha.1 hb.1, ?_⟩
        intro k hk hk₀ hkadd hkproj g hg
        exact (ha.2 k hk hk₀ hkadd hkproj g hg).add (hb.2 k hk hk₀ hkadd hkproj g hg)
      smul_mem' := by
        intro c a ha
        refine ⟨B.smul_mem c ha.1, ?_⟩
        intro k hk hk₀ hkadd hkproj g hg
        exact (ha.2 k hk hk₀ hkadd hkproj g hg).smul c }
  let L : (E → ℂ) →ₗ[ℂ] (E₀ v∞ → ℂ) :=
    { toFun := fun g => g ∘ loc
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let d₀ : DecidableEq V := inferInstance
  let d₁ : DecidableEq V := Classical.decEq V
  let span (d : DecidableEq V) := letI := d; kpSelectedPlaceSliceSpan φ ⟨v∞, hvS⟩
  let embed (d : DecidableEq V) := letI := d; D.localEmbedding v∞
  have hspan : span d₁ ≤ W.map L := by
    apply kpSelectedSliceSpan_le D S ⟨v∞, hvS⟩ f φ Φ hΦ hfactor
    intro z hz
    change (fun x => f (embed d₁ x * D.coverMap z)) ∈ W.map L
    rw [congrArg embed (Subsingleton.elim d₁ d₀)]
    let b := D.coverMap z
    have hb : (P).component (p b) = 1 := by
      have he (x : AdelicGL K r) :
          kpAdelicGLEval r v∞ x = ArchimedeanPlaceModel.completionComponent (P).place x :=
        Units.ext (Matrix.ext fun _ _ => rfl)
      change z v∞ = 1 at hz
      change (P).component (p (D.coverMap z)) = _
      rw [ArchimedeanPlaceModel.component, MonoidHom.comp_apply, ← he,
        kpAdelicGLEval_projection_coverMap, hz]
      exact map_one _
    refine ⟨Whittaker.rightTranslation ℂ E b f,
      ⟨rightTranslation_mem_borelInducedFunctions U hM ω hf b, ?_⟩, rfl⟩
    intro k hk hk₀ hkadd hkproj g hg
    change KPRealAngleAmplitude n ε (fun t => f (k t * g * b))
    simp_rw [mul_assoc]
    apply hamp k hk hk₀ hkadd hkproj
    rwa [map_mul, map_mul, hb, mul_one]
  have hspan₀ : span d₀ ≤ W.map L := (congrArg span (Subsingleton.elim d₁ d₀)) ▸ hspan
  obtain ⟨g, hg, he⟩ := hspan₀ hψ
  exact ⟨g, hg.1, hg.2, he⟩

end Langlands.KazhdanPatterson
