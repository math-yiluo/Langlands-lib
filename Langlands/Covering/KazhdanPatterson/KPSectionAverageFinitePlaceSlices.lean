import Langlands.Covering.KazhdanPatterson.KPSectionAverageLaw
import Langlands.Covering.KazhdanPatterson.KPLocalSphericalVectors
import Langlands.Covering.KazhdanPatterson.KPLocalExceptionalSphericalWhittakerStatement
import Langlands.Covering.KazhdanPatterson.KPSelectedPlaceTensorExpansion
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing
import Langlands.Covering.KazhdanPatterson.PureTensorLocalLaws

/-! # Smooth finite-place slices of a selected star average -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Function _root_.MeasureTheory NumberField _root_.Topology
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ q, TopologicalSpace (D.localCocycle q).Extension]
  [∀ q, IsTopologicalGroup (D.localCocycle q).Extension]
  (hOpen : ∀ᶠ q in cofinite, IsOpen (D.liftedLevel q : Set (D.localCocycle q).Extension))
  (hπ : ∀ q, IsLocalHomeomorph (projection (D.localCocycle q)))
  (c : ℤ) (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (H : ∀ q, Subgroup (D.localCocycle q).Extension)
  (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
  (χ : kpAdelicLocalProduct D H →* ℂˣ)

local notation "V" => KTheory.NumberFieldPlace K
local notation "G" => D.cocycle.Extension
local notation "E" q:max => NormalizedTwoCocycle.Extension (D.localCocycle q)
local notation "p" => kpNumberFieldAdelicProjection D
local notation "Hs" => kpAdelicLocalProduct D H
local notation "Q" => kpStarQuotient D c σ H
local notation "hB" => hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)
local notation "Γ" => kpEisensteinSections D c σ hOpen hπ hA hσ

private local instance : TopologicalSpace G := D.adelicTopology
private local instance : MeasurableSpace Q := borel Q
private local instance : BorelSpace Q := ⟨rfl⟩

/-- Every element of a finite-place slice span of a selected star factor is
a smooth section of the corresponding local inducing character. -/
def KPSectionAverageFinitePlaceSlicesStatement (μ : Measure Q) : Prop :=
  SMulInvariantMeasure Hs Q μ → IsKPLocalMaximalAbelianFamily D H →
  ∀ (hcH : kpPowerCenterPreimage D c ≤ Hs)
    (ω : kpPowerCenterPreimage D c →* ℂˣ), IsKPStarCharacter D c σ Hs hcH ω χ →
  ∀ f ∈ Γ ω, ∀ (S : Finset V) (φ : (∀ q : S, E q.val) → ℂ) (Φ : ∀ q, E q → ℂ),
    (∀ q ∉ S, Φ q 1 = 1) →
    (∀ z : D.RestrictedLocalCovers,
      kpSectionAverage p Hs (kpRationalPowerCenterSubgroup D c σ) hB χ μ f (D.coverMap z) =
        φ (fun q => z q.val) * ∏ᶠ q : {q // q ∉ S}, Φ q.val (z q.val)) →
    ∀ (v : Global.FinitePlace K) (hv : Sum.inl v ∈ S),
      ∀ ψ ∈ kpSelectedPlaceSliceSpan φ ⟨.inl v, hv⟩,
        ψ ∈ kpLocalInducedFunctions D hA (.inl v) (H (.inl v))
          (kpLocalSphericalCharacter D H hB χ (.inl v))

set_option maxHeartbeats 800000 in
/-- The left inducing law and a common open right stabilizer pass to the span. -/
theorem kpSectionAverageFinitePlaceSlices (μ : Measure Q) :
    KPSectionAverageFinitePlaceSlicesStatement D hOpen hπ c hA σ hσ H hT χ μ := by
  intro hμ hH hcH ω hχ f hf S φ Φ hΦ hφ v hv ψ hψ
  let : SMulInvariantMeasure Hs Q μ := hμ
  let avg := kpSectionAverage p Hs (kpRationalPowerCenterSubgroup D c σ) hB χ μ f
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  have hlaw := isBorelInducedLaw_kpSectionAverage D c hOpen hπ hA σ hσ H hT χ μ hH hχ hf
  let q : V := .inl v
  let i : S := ⟨q, hv⟩
  let e := D.localEmbedding q
  let J : Subgroup (E q) :=
    { carrier := {k | ∀ g, f (g * e k) = f g}
      one_mem' := fun g => by rw [map_one, mul_one]
      mul_mem' := fun hk hl g => by rw [map_mul, ← mul_assoc, hl, hk]
      inv_mem' := fun {k} hk g => by
        have h := hk (g * e k⁻¹)
        rw [map_inv, inv_mul_cancel_right] at h
        simpa only [map_inv] using h.symm }
  have hJ : IsOpen (J : Set (E q)) := by
    apply J.isOpen_of_mem_nhds (g := 1)
    have he : Tendsto e (𝓝 (1 : E q)) (𝓝 (1 : G)) := by
      have he' : Tendsto e (𝓝 (1 : E q)) (𝓝 (e 1)) :=
        (D.continuous_localEmbedding hOpen q).continuousAt
      rwa [map_one] at he'
    have hlevel : ∀ᶠ x in 𝓝 (1 : G),
        AdelicGL.infinite K r (p x) = 1 → ∀ g, f (g * x) = f g := hf.1.2.2.1
    filter_upwards [he hlevel] with k hk
    exact hk (infinite_kpNumberFieldAdelicProjection_localEmbedding D v k)
  let C (g : E q → ℂ) := ∀ (m : H q) (u x : E q), u ∈ kpLocalLiftedUnipotent D hA q →
    g (m.val * u * x) = (kpLocalSphericalCharacter D H hB χ q m : ℂ) * g x
  let R (g : E q → ℂ) := ∀ x, ∀ k ∈ J, g (x * k) = g x
  suffices h : C ψ ∧ R ψ by exact ⟨h.1, J, hJ, h.2⟩
  refine Submodule.span_induction («p» := fun g _ => C g ∧ R g) ?_ ?_ ?_ ?_ hψ
  · rintro _ ⟨y, rfl⟩
    let z : D.RestrictedLocalCovers :=
      ⟨fun q' => if h : q' ∈ S then y ⟨q', h⟩ else 1,
        S.finite_toSet.eventually_cofinite_notMem.mono fun q' hq' => by
          change q' ∉ S at hq'
          change (if h : q' ∈ S then y ⟨q', h⟩ else 1) ∈ D.liftedLevel q'
          rw [dite_eq_right hq']
          exact (D.liftedLevel q').one_mem⟩
    have hy (x : E q) :
        φ (update y i x) = avg (D.coverMap (D.replaceAt z q x)) := by
      unfold avg
      rw [hφ]
      have hSel : (fun t : S => D.replaceAt z q x t.val) = update y i x := by
        funext t
        by_cases ht : t = i
        · subst t
          rw [D.replaceAt_apply_self, update_self]
        · rw [D.replaceAt_apply_of_ne z (fun h => ht (Subtype.ext h)), update_of_ne ht]
          exact dite_eq_left t.property
      have hOutside (t : {t // t ∉ S}) : Φ t.val (D.replaceAt z q x t.val) = 1 := by
        have ht : t.val ≠ q := by
          intro ht
          exact t.property (by simpa only [ht] using hv)
        rw [D.replaceAt_apply_of_ne z ht]
        exact (congrArg (Φ t.val) (dite_eq_right t.property)).trans (hΦ t.val t.property)
      rw [hSel, finprod_congr hOutside, finprod_one, mul_one]
    constructor
    · intro m u x hu
      change φ (update y i (m.val * u * x)) =
        (kpLocalSphericalCharacter D H hB χ q m : ℂ) * φ (update y i x)
      rw [hy, hy, mul_assoc, ← D.localEmbedding_mul_coverMap_replaceAt,
        ← D.localEmbedding_mul_coverMap_replaceAt]
      let a := kpLocalSubgroupEmbedding D H q m
      let g := D.coverMap (D.replaceAt z q x)
      calc
        avg (a.val * (D.localEmbedding q u * g)) =
            (kpLocalSphericalCharacter D H hB χ q m : ℂ) * avg (D.localEmbedding q u * g) :=
          hlaw.1 a _
        _ = _ := congrArg ((kpLocalSphericalCharacter D H hB χ q m : ℂ) * ·)
          (apply_localEmbedding_mul_of_mem_kpLocalLiftedUnipotent D hA U.lift
            U.isUnipotentLift hlaw.2 q hu g)
    · intro x k hk
      change φ (update y i (x * k)) = φ (update y i x)
      rw [hy, hy, ← D.coverMap_replaceAt_mul_localEmbedding]
      exact kpSectionAverage_mul_right_of_invariant D c σ H hT χ μ (e k) hk _
  · simp [C, R]
  · intro a b _ _ ha hb
    exact ⟨fun m u x hu => by simp only [Pi.add_apply, ha.1 m u x hu, hb.1 m u x hu, mul_add],
      fun x k hk => by simp only [Pi.add_apply, ha.2 x k hk, hb.2 x k hk]⟩
  · intro a g _ hg
    exact ⟨fun m u x hu => by
      simp only [Pi.smul_apply, smul_eq_mul, hg.1 m u x hu, mul_left_comm a],
      fun x k hk => by simp only [Pi.smul_apply, hg.2 x k hk]⟩

end Langlands.KazhdanPatterson
