import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLinearity
import Langlands.Covering.KazhdanPatterson.KPFiniteFlatTranslation
import Langlands.Covering.KazhdanPatterson.KPFlatWhittakerContinuity
import Langlands.Covering.KazhdanPatterson.KPSemilocalWhittakerSpanning

/-! # Finite right translations of the Whittaker coefficient and its residue -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField Set Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic Langlands.Global.PrimitiveAdelicHeight
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {n r : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (j : KPComplexPlaceLiftFamily D)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "Place" => NumberField.InfinitePlace K
local notation "Parameters" => (Fin r → ℂ)
local notation "Heights" => (Fin r → ℝ)

set_option maxHeartbeats 1600000 in
/-- Finite right translation yields finitely many base sections with the same complex factors.
On the dominant chamber their Whittaker coefficients at `1`, with the height exponential
coefficients, sum to the coefficient at the finite translate. On the residue space all
height coefficients specialize to one, and right equivariance of the residue gives the
corresponding identity for the exceptional Whittaker coefficients. -/
theorem exists_kpFiniteWhittakerRightTranslation
    {ε : A →* ℂˣ} {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Heights}
    (hω : IsKPEisensteinCharacter D c σ ε ω) (hl : IsKPEisensteinExponent D c ω l)
    {k : Place → Fin r → ℤ} {s : Place → Parameters}
    {f : E → ℂ} (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    {G : kpFiniteAdelicCover D → ℂ} {F₀ : Place → GeneralLinear r ℂ → ℂ}
    (hfG : IsKPComplexSectionFactorization D j f G F₀)
    (hG : ∀ F : Place → Parameters → GeneralLinear r ℂ → ℂ,
      (∀ w, IsKPComplexFlatFamily (k w) (F w)) →
      ∃ g ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        IsKPComplexSectionFactorization D j g G (fun w => F w (s w)))
    (ψ : AddChar (Adeles K) Circle) (hψ : Continuous ψ)
    (hψK : ∀ a : K, ψ (algebraMap K (Adeles K) a) = 1)
    (θ : ↥(kpEisensteinSections D c σ hOpen hπ hA hσ ω) →ₗ[ℂ] E → ℂ)
    (hθinv : letI := D.adelicTopology
      ∀ g, θ g ∈ continuousRationalInvariantFunctions σ)
    (h : kpFiniteAdelicCover D)
    (hθright : ∀ g : ↥(kpEisensteinSections D c σ hOpen hπ hA hσ ω),
      (∀ x, (g : E → ℂ) x = f (x * h)) → θ g = fun x => θ ⟨f, hf⟩ (x * h)) :
    letI := D.adelicTopology
    let S := kpEisensteinSections D c σ hOpen hπ hA hσ ω
    let W := borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ
    ∃ (T : Finset Heights) (a : Heights → Parameters → ℂ)
      (fs : Heights → S) (Gs : Heights → kpFiniteAdelicCover D → ℂ),
      (∀ t, Differentiable ℂ (a t) ∧ a t 0 = 1) ∧
      (∀ t, IsKPComplexSectionFactorization D j (fs t) (Gs t) F₀) ∧
      (∀ t, ∀ F : Place → Parameters → GeneralLinear r ℂ → ℂ,
        (∀ w, IsKPComplexFlatFamily (k w) (F w)) →
        ∃ g ∈ S, IsKPComplexSectionFactorization D j g (Gs t) (fun w => F w (s w))) ∧
      (∀ ν ∈ kpEisensteinConvergenceSet l,
        W (kpEisensteinSeries D σ (flatBorelFamily p f ν)) h =
          ∑ t ∈ T, a t ν * W (kpEisensteinSeries D σ (flatBorelFamily p (fs t) ν)) 1) ∧
      W (θ ⟨f, hf⟩) h = ∑ t ∈ T, W (θ (fs t)) 1 := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let S := kpEisensteinSections D c σ hOpen hπ hA hσ ω
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  let W := borelWhittakerCoefficient U ψ
  let C := continuousRationalInvariantFunctions σ
  obtain ⟨L, hL, hLU, hLrat⟩ := exists_continuous_compatibleBorelLift D hOpen hπ hA σ hσ
  let Wlin : C →ₗ[ℂ] E → ℂ :=
    { toFun := fun g => W g
      map_add' := fun g g' =>
        borelWhittakerCoefficient_add U L hL hLU hLrat ψ hψ hψK g.property g'.property
      map_smul' := fun a g =>
        borelWhittakerCoefficient_smul U L hL hLU hLrat ψ hψ hψK g.property a }
  obtain ⟨T, χ, hχ, hflat⟩ := exists_flatBorelFamily_finiteRightTranslation D h
  let a (t : Heights) (ν : Parameters) := Complex.exp (∑ i, (t i : ℂ) * ν i)
  let R (t : Heights) (g : E → ℂ) (x : E) := χ t (iwasawaHeightIncrement (p h) (p x)) * g (x * h)
  have hR (t : Heights) {g : E → ℂ} (hg : g ∈ S) : R t g ∈ S :=
    iwasawaHeightShiftProfile_mul_mem_kpEisensteinSections D c hOpen hπ hA σ hσ
      (rightTranslation_mem_kpEisensteinSections D c hOpen hπ hA σ hσ hg h) (hχ t) (p h)
  let fs (t : Heights) : S := ⟨R t f, hR t hf⟩
  let Gs (t : Heights) (x : kpFiniteAdelicCover D) :=
    χ t (iwasawaHeightIncrement (p h) (p x)) * G (x * h)
  have hflat' (ν : Parameters) (x : E) :
      flatBorelFamily p f ν (x * h) = ∑ t ∈ T, a t ν * flatBorelFamily p (fs t) ν x :=
    hflat f ν x
  have ha0 (t : Heights) : a t 0 = 1 := by simp [a]
  refine ⟨T, a, fs, Gs, fun t => ⟨by dsimp [a]; fun_prop, ha0 t⟩,
    fun t => hfG.heightProfile_finiteRightTranslate D h (χ t), ?_, ?_, ?_⟩
  · intro t F hF
    obtain ⟨g, hg, hgG⟩ := hG F hF
    exact ⟨R t g, hR t hg, hgG.heightProfile_finiteRightTranslate D h (χ t)⟩
  · intro ν hν
    let Eis (g : E → ℂ) := kpEisensteinSeries D σ (flatBorelFamily p g ν)
    have hsum (x : E) : Eis f (x * h) = ∑ t ∈ T, a t ν * Eis (fs t) x := by
      change (∑' q : RationalParabolicCosets K (BlockShape.singletons r),
        flatBorelFamily p f ν (σ (Quotient.out q) * (x * h))) = _
      simp_rw [← mul_assoc, hflat' ν]
      rw [Summable.tsum_finsetSum fun t _ =>
        (summable_kpEisenstein_flatBorelFamily D c hOpen hπ hA σ hσ ω hω hl hν
          (fs t).property x).mul_left (a t ν)]
      exact Finset.sum_congr rfl fun t _ => tsum_mul_left
    have hEis (t : Heights) : Eis (fs t) ∈ C := by
      have hF := flatBorelFamily_mem_kpEisensteinSections D c hOpen hπ hA σ hσ (fs t).property ν
      exact ⟨kpEisensteinSeries_continuous D σ c hOpen hπ hA hσ hF
        (hasSummableBorelMajorants_flatBorelFamily D c hOpen hπ hA σ hσ hω hl (fs t).property hν),
        kpEisensteinSeries_isRationalInvariant D σ c hOpen hπ hA hσ hF⟩
    let es (t : Heights) : C := ⟨Eis (fs t), hEis t⟩
    have hw := congrFun (map_sum Wlin (fun t => a t ν • es t) T) 1
    simp only [map_smul] at hw
    change W ((∑ t ∈ T, a t ν • es t : C) : E → ℂ) 1 =
      (∑ t ∈ T, a t ν • W (Eis (fs t))) 1 at hw
    have hcoe : ((∑ t ∈ T, a t ν • es t : C) : E → ℂ) =
        fun x => ∑ t ∈ T, a t ν * Eis (fs t) x := by
      funext x
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      exact Finset.sum_congr rfl fun _ _ => rfl
    rw [hcoe] at hw
    rw [← one_mul (h : E), ← borelWhittakerCoefficient_mul_right U ψ, funext hsum]
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hw
  · have hfsum (x : E) : ((∑ t ∈ T, fs t : S) : E → ℂ) x = f (x * h) := by
      simpa only [Submodule.coe_sum, Finset.sum_apply, flatBorelFamily_zero,
        ha0, one_mul] using (hflat' 0 x).symm
    have hθsum : θ (∑ t ∈ T, fs t) = fun x => θ ⟨f, hf⟩ (x * h) :=
      hθright _ hfsum
    let rs (t : Heights) : C := ⟨θ (fs t), hθinv (fs t)⟩
    have hw := congrFun (map_sum Wlin rs T) 1
    change W ((∑ t ∈ T, rs t : C) : E → ℂ) 1 = (∑ t ∈ T, W (θ (fs t))) 1 at hw
    rw [← one_mul (h : E), ← borelWhittakerCoefficient_mul_right U ψ, ← hθsum, map_sum]
    simpa only [Submodule.coe_sum, Finset.sum_apply] using hw

end Langlands.KazhdanPatterson
