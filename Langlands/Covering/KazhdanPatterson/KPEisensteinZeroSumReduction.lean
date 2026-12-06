import Langlands.Analysis.Meromorphic.ScalarIdentity
import Langlands.Covering.GenuineBorelDeterminantTwist
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationStatement

/-! # Reduction of the Kazhdan–Patterson continuation to zero-sum parameters -/

noncomputable section

set_option autoImplicit false

universe u v

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.GeneralLinear NumberField
open Langlands.Covering.GenuineAutomorphic Langlands.Analysis.Meromorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction

/-- Sum of the coordinates of a Borel parameter. -/
def borelParameterSum (r : ℕ) : (Fin r → ℂ) →L[ℂ] ℂ :=
  ∑ i, ContinuousLinearMap.proj i

@[simp]
theorem borelParameterSum_apply {r : ℕ} (ν : Fin r → ℂ) :
    borelParameterSum r ν = ∑ i, ν i := by
  simp [borelParameterSum, sum_apply]

/-- The parameter space of the Borel flat family with zero coordinate sum. -/
abbrev BorelZeroSumParameters (r : ℕ) := (borelParameterSum r).ker

/-- The mean Borel exponent, with value zero in rank zero. -/
def borelParameterMean (r : ℕ) : (Fin r → ℂ) →L[ℂ] ℂ :=
  (r : ℂ)⁻¹ • borelParameterSum r

private theorem borelParameterMean_apply {r : ℕ} (ν : Fin r → ℂ) :
    borelParameterMean r ν = (r : ℂ)⁻¹ * ∑ i, ν i := by
  simp [borelParameterMean, smul_eq_mul]

/-- Subtracting the mean exponent projects onto the zero-sum parameter space. -/
def borelZeroSumProjection (r : ℕ) : (Fin r → ℂ) →L[ℂ] BorelZeroSumParameters r := by
  let C : ℂ →L[ℂ] (Fin r → ℂ) := ContinuousLinearMap.pi fun _ => ContinuousLinearMap.id ℂ ℂ
  refine (ContinuousLinearMap.id ℂ (Fin r → ℂ) - C.comp (borelParameterMean r)).codRestrict _ ?_
  intro ν
  change borelParameterSum r (fun i => ν i - borelParameterMean r ν) = 0
  by_cases hr : (r : ℂ) = 0
  · have hr' : r = 0 := by exact_mod_cast hr
    subst r
    simp
  · rw [borelParameterSum_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, borelParameterMean_apply, ← mul_assoc,
      mul_inv_cancel₀ hr, one_mul, sub_self]

@[simp]
theorem borelZeroSumProjection_apply {r : ℕ} (ν : Fin r → ℂ) (i : Fin r) :
    (borelZeroSumProjection r ν : Fin r → ℂ) i = ν i - borelParameterMean r ν :=
  rfl

private theorem borelParameter_decompose {r : ℕ} (ν : Fin r → ℂ) :
    (fun i => (borelZeroSumProjection r ν : Fin r → ℂ) i + borelParameterMean r ν) = ν := by
  funext i
  exact sub_add_cancel _ _

private theorem borelZeroSumProjection_add_const {r : ℕ} (ν : BorelZeroSumParameters r) (z : ℂ) :
    borelZeroSumProjection r (fun i => (ν : Fin r → ℂ) i + z) = ν := by
  apply Subtype.ext
  funext i
  have hr : (r : ℂ) ≠ 0 := by exact_mod_cast (Fin.pos i).ne'
  have hs : ∑ j, (ν : Fin r → ℂ) j = 0 := by
    exact (borelParameterSum_apply ν.val).symm.trans ν.property
  simp only [borelZeroSumProjection_apply, borelParameterMean_apply, Finset.sum_add_distrib, hs,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, zero_add, ← mul_assoc,
    inv_mul_cancel₀ hr, one_mul, add_sub_cancel_right]

/-- The Weyl permutation preserves the zero-sum parameter space. -/
def borelZeroSumPermute {r : ℕ} (w : Equiv.Perm (Fin r)) (ν : BorelZeroSumParameters r) :
    BorelZeroSumParameters r :=
  ⟨fun i => (ν : Fin r → ℂ) (w⁻¹ i), by
    change borelParameterSum r (fun i => (ν : Fin r → ℂ) (w⁻¹ i)) = 0
    rw [borelParameterSum_apply, Equiv.sum_comp w⁻¹]
    exact (borelParameterSum_apply ν.val).symm.trans ν.property⟩

private theorem borelParameterMean_permute {r : ℕ} (w : Equiv.Perm (Fin r)) (ν : Fin r → ℂ) :
    borelParameterMean r (fun i => ν (w⁻¹ i)) = borelParameterMean r ν := by
  rw [borelParameterMean_apply, borelParameterMean_apply, Equiv.sum_comp w⁻¹]

private theorem borelZeroSumProjection_permute {r : ℕ} (w : Equiv.Perm (Fin r)) (ν : Fin r → ℂ) :
    borelZeroSumProjection r (fun i => ν (w⁻¹ i)) =
      borelZeroSumPermute w (borelZeroSumProjection r ν) := by
  apply Subtype.ext
  funext i
  simp only [borelZeroSumPermute, borelZeroSumProjection_apply, borelParameterMean_permute]

private theorem borelZeroSumProjection_surjective (r : ℕ) :
    Function.Surjective (borelZeroSumProjection r) := fun ν =>
  ⟨ν.val, by simpa using borelZeroSumProjection_add_const ν 0⟩

private theorem isConnected_preimage_borelZeroSumProjection {r : ℕ}
    {W : Set (BorelZeroSumParameters r)} (hW : IsConnected W) :
    IsConnected (borelZeroSumProjection r ⁻¹' W) := by
  let C : BorelZeroSumParameters r × ℂ → (Fin r → ℂ) := fun q i => q.1.val i + q.2
  have hC : Continuous C := continuous_pi fun i =>
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).add continuous_snd
  have himage : borelZeroSumProjection r ⁻¹' W = C '' (W ×ˢ Set.univ) := by
    ext ν
    constructor
    · intro hν
      exact ⟨⟨borelZeroSumProjection r ν, borelParameterMean r ν⟩, ⟨hν, Set.mem_univ _⟩,
        borelParameter_decompose ν⟩
    · rintro ⟨⟨ν, z⟩, hν, rfl⟩
      change borelZeroSumProjection r (fun i => ν.val i + z) ∈ W
      rw [borelZeroSumProjection_add_const]
      exact hν.1
  rw [himage]
  exact (hW.prod isConnected_univ).image C hC.continuousOn

private theorem meromorphic_borelZeroSumProjection {r : ℕ} {a : BorelZeroSumParameters r → ℂ}
    {U : Set (BorelZeroSumParameters r)}
    (ha : IsMeromorphicOn 𝓘(ℂ, BorelZeroSumParameters r) a U) :
    IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ) (fun ν => a (borelZeroSumProjection r ν))
      (borelZeroSumProjection r ⁻¹' U) := by
  let T := borelZeroSumProjection r
  have hsurj := borelZeroSumProjection_surjective r
  have hopen : IsOpenMap T := T.toLinearMap.isOpenMap_of_finiteDimensional hsurj
  refine ⟨ha.1.preimage T.continuous, ha.2.1.preimage hopen, ?_, fun x => ?_⟩
  · exact isHolomorphicOn_iff_differentiableOn_scalar.mpr
      ((isHolomorphicOn_iff_differentiableOn_scalar.mp ha.2.2.1).comp
        T.differentiable.differentiableOn (Set.mapsTo_preimage _ _))
  · obtain ⟨W, hWo, hWc, hxW, d, n, hd, ⟨y, hyW, hyd⟩, hn, hdn⟩ := ha.2.2.2 (T x)
    obtain ⟨z, rfl⟩ := hsurj y
    refine ⟨T ⁻¹' W, hWo.preimage T.continuous, isConnected_preimage_borelZeroSumProjection hWc,
      hxW, fun ν => d (T ν), fun ν => n (T ν), ?_, ⟨z, hyW, hyd⟩, ?_, fun ν hν => hdn (T ν) hν⟩
    · exact (hd.differentiableOn.comp T.differentiable.differentiableOn
        (Set.mapsTo_preimage _ _)).mdifferentiableOn
    · exact isHolomorphicOn_iff_differentiableOn_scalar.mpr
        ((isHolomorphicOn_iff_differentiableOn_scalar.mp hn).comp
          T.differentiable.differentiableOn (Set.mapsTo_preimage _ _))

private theorem meromorphic_univ_of_differentiable {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℂ X] {f : X → ℂ} (hf : Differentiable ℂ f) :
    IsMeromorphicOn 𝓘(ℂ, X) f Set.univ := by
  have hhol := isHolomorphicOn_iff_differentiableOn_scalar.mpr
    (hf.differentiableOn (s := Set.univ))
  refine ⟨isOpen_univ, dense_univ, hhol, fun x => ?_⟩
  exact ⟨Set.univ, isOpen_univ, isConnected_univ, Set.mem_univ x, fun _ => 1, f,
    (differentiableOn_const (1 : ℂ)).mdifferentiableOn, ⟨x, Set.mem_univ x, one_ne_zero⟩,
    hhol, fun y _ => one_smul ℂ (f y)⟩

section Continuation

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type v}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

local notation "E" => D.cocycle.Extension
local notation "Ω" => (kpPowerCenterPreimage D c →* ℂˣ)
local notation "Z" => BorelZeroSumParameters r

/-- The continuation, convergence-range comparisons and Weyl equations restricted to the
zero-sum complex parameters. -/
def KPEisensteinZeroSumContinuationProperties : Prop :=
  ∃ (Eis : Ω → Z → (E → ℂ) → E → ℂ)
    (Mw : Equiv.Perm (Fin r) → Ω → Z → (E → ℂ) → E → ℂ) (U : Ω → Set Z),
    ∀ (ω : Ω) (l : Fin r → ℝ),
      IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
      (∀ ν : Z, IsKPEisensteinDominant (fun i => l i + (ν.val i).re) →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        ∀ F : (Fin r → ℂ) → E → ℂ, IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F →
          Eis ω ν f = kpEisensteinSeries D σ (F ν.val) ∧
            ∀ (w : Equiv.Perm (Fin r)) (g : E) (t : Fin r → Ideles K),
              IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t →
              letI := D.adelicTopology
              borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
                  w (F ν.val) g =
                borelHeightCharacter (fun i => ν.val (w⁻¹ i)) t * Mw w ω ν f g) ∧
      (∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω, ∀ g : E,
        IsMeromorphicOn 𝓘(ℂ, Z) (fun ν => Eis ω ν f g) (U ω) ∧
          ∀ w : Equiv.Perm (Fin r), IsMeromorphicOn 𝓘(ℂ, Z) (fun ν => Mw w ω ν f g) (U ω)) ∧
      (∀ (w : Equiv.Perm (Fin r)) (ω₁ : Ω),
        IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K w)) ω ω₁ →
        ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
          (∀ ν ∈ U ω, Mw w ω ν f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω₁) ∧
          ∀ ν ∈ U ω, borelZeroSumPermute w ν ∈ U ω₁ →
            Eis ω ν f = Eis ω₁ (borelZeroSumPermute w ν) (Mw w ω ν f) ∧
              ∀ w' : Equiv.Perm (Fin r),
                Mw (w' * w) ω ν f = Mw w' ω₁ (borelZeroSumPermute w ν) (Mw w ω ν f))

set_option backward.isDefEq.respectTransparency false in
/-- A zero-sum continuation with the indicated Weyl equations gives the continuation and
equations in the full parameter space. -/
theorem kpEisensteinContinuationProperties_of_zeroSum
    (h : KPEisensteinZeroSumContinuationProperties D c hOpen hπ hA σ hσ ε μ) :
    KPEisensteinContinuationProperties D c hOpen hπ hA σ hσ ε μ := by
  obtain ⟨Eis₀, Mw₀, U₀, h₀⟩ := h
  let p := kpNumberFieldAdelicProjection D
  let Eis := fun (ω : Ω) (ν : Fin r → ℂ) (f : E → ℂ) (g : E) =>
    borelDeterminantTwist (p g) (borelParameterMean r ν) * Eis₀ ω (borelZeroSumProjection r ν) f g
  let Mw := fun (w : Equiv.Perm (Fin r)) (ω : Ω) (ν : Fin r → ℂ) (f : E → ℂ) =>
    Mw₀ w ω (borelZeroSumProjection r ν) f
  let U := fun ω : Ω => borelZeroSumProjection r ⁻¹' U₀ ω
  refine ⟨Eis, Mw, U, fun ω l hω hl => ?_⟩
  obtain ⟨hchamber, hmero, hweyl⟩ := h₀ ω l hω hl
  refine ⟨?_, ?_, ?_⟩
  · intro ν hν f hf F hF
    have hproj : IsKPEisensteinDominant
        (fun i => l i + ((borelZeroSumProjection r ν).val i).re) := by
      intro i j hij
      simp only [borelZeroSumProjection_apply, Complex.sub_re]
      linarith [hν i j hij]
    obtain ⟨hE, hM⟩ := hchamber (borelZeroSumProjection r ν) hproj f hf
      (flatBorelFamily p f) (isFlatBorelFamily_flatBorelFamily p f)
    refine ⟨?_, ?_⟩
    · funext g
      have hs : p.comp σ = AdelicGL.rational K r := MonoidHom.ext hσ
      have he := genuineEisensteinSeries_flat_add_const hs (BlockShape.singletons r) f
        (borelZeroSumProjection r ν).val (borelParameterMean r ν) g
      simpa only [Eis, hE, hF.eq_flatBorelFamily, kpEisensteinSeries, borelParameter_decompose]
        using he.symm
    · intro w g t ht
      let _ := D.adelicTopology
      have hw : (fun i => (borelZeroSumProjection r ν).val (w⁻¹ i) + borelParameterMean r ν) =
          (fun i => ν (w⁻¹ i)) :=
        congrArg (fun a : Fin r → ℂ => fun i => a (w⁻¹ i)) (borelParameter_decompose ν)
      have hm := (borelIntertwiningIntegral_height_mul_add_const_iff
        (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ w f
        (borelZeroSumProjection r ν).val (borelParameterMean r ν) g ht
        (Mw₀ w ω (borelZeroSumProjection r ν) f g)).mpr (hM w g t ht)
      simpa only [Mw, hF.eq_flatBorelFamily, borelParameter_decompose, hw] using hm
  · intro f hf g
    obtain ⟨hE, hM⟩ := hmero f hf g
    have hpow : Differentiable ℂ
        (fun ν : Fin r → ℂ => borelDeterminantTwist (p g) (borelParameterMean r ν)) :=
      (differentiable_borelDeterminantTwist (p g)).comp (borelParameterMean r).differentiable
    refine ⟨?_, fun w => meromorphic_borelZeroSumProjection (hM w)⟩
    have hmul :=
      (meromorphic_univ_of_differentiable hpow).mul (meromorphic_borelZeroSumProjection hE)
    rw [Set.univ_inter] at hmul
    change IsMeromorphicOn 𝓘(ℂ, Fin r → ℂ)
      ((fun ν : Fin r → ℂ => borelDeterminantTwist (p g) (borelParameterMean r ν)) *
        (fun ν => Eis₀ ω (borelZeroSumProjection r ν) f g)) (U ω)
    exact hmul
  · intro w ω₁ hconj f hf
    obtain ⟨hmem, heq⟩ := hweyl w ω₁ hconj f hf
    refine ⟨fun ν hν => hmem (borelZeroSumProjection r ν) hν, ?_⟩
    intro ν hν hwν
    have hw : borelZeroSumPermute w (borelZeroSumProjection r ν) ∈ U₀ ω₁ := by
      rw [← borelZeroSumProjection_permute]
      exact hwν
    obtain ⟨hE, hM⟩ := heq (borelZeroSumProjection r ν) hν hw
    refine ⟨?_, ?_⟩
    · funext g
      simp only [Eis, Mw, borelParameterMean_permute, borelZeroSumProjection_permute, hE]
    · intro w'
      simpa only [Mw, borelZeroSumProjection_permute] using hM w'

end Continuation

end Langlands.KazhdanPatterson
