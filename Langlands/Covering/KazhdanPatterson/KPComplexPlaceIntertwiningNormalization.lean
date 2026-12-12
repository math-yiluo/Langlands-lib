import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningNormalization
import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningEntire
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceSimpleNormalization
import Langlands.Covering.GenuineBorelCompactIntertwining
import Langlands.Global.Factors.HeckeArchimedeanZeta
import Langlands.LocalFactor.ArchimedeanGamma

/-! # Reciprocal Hecke normalization at a split complex place -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.KazhdanPatterson

open NumberField _root_.MeasureTheory Langlands.Archimedean Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic Langlands.Global.HeckeFunctionalEquation
open Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open scoped Classical NNReal

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  {v : NumberField.InfinitePlace K} (hv : v.IsComplex)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "Pᵥ" => ArchimedeanPlaceModel.ofIsComplex hv
local notation "V" => (Fin r → ℂ)
local notation "M" => kpPowerCenterPreimage D c
local notation "I(" w ")" => permutationInversions r w

private theorem complexPresentation_parameters {χ : HeckeCharacter K} {d d' : ComplexCharacterData}
    (hd : IsComplexCharacterPresentation hv (χ.infiniteComponent v) d)
    (hd' : IsComplexCharacterPresentation hv (χ.infiniteComponent v) d') :
    d'.weight = d.weight ∧ d'.exponent = d.exponent := by
  let e := InfinitePlace.Completion.ringEquivComplexOfIsComplex hv
  have he (z : ℂˣ) : d'.character z = d.character z := by
    let x := Units.map e.symm.toMonoidHom z
    have hx : Units.map e.toMonoidHom x = z := Units.ext (e.apply_symm_apply _)
    rw [← hx]
    exact (hd' x).trans (hd x).symm
  have h (z : ℂˣ) : d'.character z = (d.inverse.character z)⁻¹ := by
    change d'.character z = ((d.character z)⁻¹)⁻¹
    rw [he z, inv_inv]
  obtain ⟨hw, hexp⟩ := ComplexCharacterData.weight_eq_neg_and_exponent_eq_neg_of_inv d.inverse d' h
  exact ⟨by simpa [ComplexCharacterData.inverse] using hw,
    by simpa [ComplexCharacterData.inverse] using hexp⟩

variable [TopologicalSpace D.cocycle.Extension] {σ : RationalGL K r →* D.cocycle.Extension}
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  (η : kpPowerCenterPreimage D c →* ℂˣ)

/-- At a split complex place, a standard intertwiner of a smooth adelic flat family
has holomorphic continuation after multiplication by the reciprocal local Hecke
factor for each input inversion. -/
def KPComplexPlaceIntertwiningNormalizationStatement : Prop :=
  (∀ a : A, a ^ n = 1) → Continuous η →
    ∀ (s : GeneralLinear r ℂ →* E) (_hs : ∀ x, p (s x) = (Pᵥ).inclusion r x),
      Continuous s → ∀ (w : Equiv.Perm (Fin r)) {l : Fin r → ℝ},
      IsKPEisensteinExponent D c η l →
      ∀ (χ : I(w) → HeckeCharacter K),
        (∀ q : I(w), IsKPRootPowerHeckeCharacter D c η q.val.1 q.val.2 (χ q)) →
      ∀ (d : I(w) → ComplexCharacterData),
        (∀ q : I(w), IsComplexCharacterPresentation hv ((χ q).infiniteComponent v) (d q)) →
      ∀ (f : E → ℂ), IsArchimedeanSmooth p f →
        (∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
          (kpEisensteinTwist D c ν η) (flatBorelFamily p f ν)) →
      ∀ g : E, ∃ H : V → ℂ,
        let gap (q : I(w)) (ν : V) :=
          (l q.val.1 + (ν q.val.1).re) - (l q.val.2 + (ν q.val.2).re)
        DifferentiableOn ℂ H {ν | ∀ q : I(w), -1 < (n : ℝ) * gap q ν} ∧
        ∀ ν : V, (∀ q : I(w), 0 < gap q ν) →
          let J := kpComplexPlaceIntertwiningIntegrand D s w (flatBorelFamily p f ν) g
          let μ := kpComplexCoordinateMeasure (InversionRoot w)
          Integrable J μ ∧
            H ν = (∏ q : I(w), (d q).lFactor.denominator (n * (ν q.val.1 - ν q.val.2))) *
              ∫ x, J x ∂μ

private theorem exists_kpComplexPlaceIntertwiningComparison
    (hA : ∀ a : A, a ^ n = 1) (hη : Continuous η)
    (s : GeneralLinear r ℂ →* E) (hs : ∀ x, p (s x) = (Pᵥ).inclusion r x)
    (hsc : Continuous s) (w : Equiv.Perm (Fin r)) {l : Fin r → ℝ}
    (hl : IsKPEisensteinExponent D c η l) (χ : I(w) → HeckeCharacter K)
    (hχ : ∀ q : I(w), IsKPRootPowerHeckeCharacter D c η q.val.1 q.val.2 (χ q))
    (d : I(w) → ComplexCharacterData)
    (hd : ∀ q : I(w), IsComplexCharacterPresentation hv ((χ q).infiniteComponent v) (d q))
    (f : E → ℂ) (hf : IsArchimedeanSmooth p f)
    (hind : ∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν η) (flatBorelFamily p f ν)) (g : E) :
    ∃ (k : Fin r → ℤ) (e : V) (g₀ : E), (Pᵥ).component (p g₀) = 1 ∧
      IsKPComplexFlatFamily k (kpComplexPlaceFlatFamily D s g₀ e f) ∧
      (∀ (q : I(w)) (ν : V), ((ν + e) q.val.1 - (ν + e) q.val.2).re =
        (l q.val.1 + (ν q.val.1).re) - (l q.val.2 + (ν q.val.2).re)) ∧
      (∀ ν : V, kpComplexIntertwiningGammaProduct n w k (ν + e) =
        ∏ q : I(w), (d q).lFactor.denominator (n * (ν q.val.1 - ν q.val.2))) ∧
      ∀ (ν : V) (x : InversionRoot w → ℂ),
        borelIwasawaHeightCharacter ν (p g₀) * kpComplexPlaceFlatFamily D s g₀ e f (ν + e)
          ((GeneralLinear.permutation r ℂ w)⁻¹ *
            ((inversionCoordinates (F := ℂ) w).symm x).val * (Pᵥ).component (p g)) =
          kpComplexPlaceIntertwiningIntegrand D s w (flatBorelFamily p f ν) g x := by
  obtain ⟨k, e, hdiag, hflat⟩ := kpComplexPlaceFlatRestriction D c hv U η hA hη s hs hsc
  have hweights (q : I(w)) : (d q).weight = (n : ℤ) * (k q.val.1 - k q.val.2) ∧
      (d q).exponent = (n : ℂ) * (e q.val.1 - e q.val.2) := by
    obtain ⟨d₀, hd₀, hw, he⟩ :=
      kpComplexPlaceRootWeights D c hv hA s hs η k e hdiag q.val.1 q.val.2 (χ q) (hχ q)
    obtain ⟨hw', he'⟩ := complexPresentation_parameters hv hd₀ (hd q)
    exact ⟨hw'.trans hw, he'.trans he⟩
  have he (q : I(w)) : (e q.val.1 - e q.val.2).re = l q.val.1 - l q.val.2 := by
    have hne := ((mem_permutationInversions_iff r w q.val).mp q.property).1.ne
    have hreal := kpComplexRootExponent_re D c hv hl hne (hχ q) (hd q)
    rw [(hweights q).2, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
      sub_zero] at hreal
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)) hreal
  let a := (Pᵥ).component (p g)
  let g₀ := (s a)⁻¹ * g
  have hg₀ : (Pᵥ).component (p g₀) = 1 := by
    simp only [g₀, map_mul, map_inv, hs, ArchimedeanPlaceModel.component_inclusion, a, inv_mul_cancel]
  have hg : s a * g₀ = g := by simp [g₀]
  let z (ν : V) := ν + e
  let B (ν : V) := borelIwasawaHeightCharacter ν (p g₀)
  let F := kpComplexPlaceFlatFamily D s g₀ e f
  have hF : IsKPComplexFlatFamily k F := hflat f hf hind g₀ hg₀
  have hgap (q : I(w)) (ν : V) :
      (z ν q.val.1 - z ν q.val.2).re =
        (l q.val.1 + (ν q.val.1).re) - (l q.val.2 + (ν q.val.2).re) := by
    have h := he q
    simp only [z, Pi.add_apply, Complex.sub_re, Complex.add_re] at h ⊢
    linarith
  have hprod (ν : V) : kpComplexIntertwiningGammaProduct n w k (z ν) =
      ∏ q : I(w), (d q).lFactor.denominator (n * (ν q.val.1 - ν q.val.2)) := by
    unfold kpComplexIntertwiningGammaProduct
    rw [← Finset.prod_coe_sort]
    refine Finset.prod_congr rfl fun q _ => ?_
    simp only [ComplexCharacterData.lFactor, complexTateL, ReciprocalEntire.denominator_shift]
    congr 1
    rw [complexSimpleGammaArgument, (hweights q).1, (hweights q).2, Int.natAbs_mul,
      Int.natAbs_natCast, ← neg_sub (k q.val.1) (k q.val.2), Int.natAbs_neg]
    push_cast
    simp only [z, Pi.add_apply]
    ring
  refine ⟨k, e, g₀, hg₀, hF, hgap, hprod, ?_⟩
  intro ν x
  change
      B ν * F (z ν) ((GeneralLinear.permutation r ℂ w)⁻¹ *
          ((inversionCoordinates (F := ℂ) w).symm x).val * a) =
        kpComplexPlaceIntertwiningIntegrand D s w (flatBorelFamily p f ν) g x
  simp only [F, B, kpComplexPlaceFlatFamily, z, add_sub_cancel_right,
    kpComplexPlaceIntertwiningIntegrand, map_mul, mul_assoc, hg]
  have hneB : borelIwasawaHeightCharacter ν (p g₀) ≠ 0 := Complex.exp_ne_zero _
  rw [← mul_assoc, mul_inv_cancel₀ hneB, one_mul]

omit [TopologicalSpace E] in
private theorem differentiable_complexPlaceComparisonHeight (g : E) :
    Differentiable ℂ (fun ν : V => borelIwasawaHeightCharacter ν (p g)) :=
  Complex.differentiable_exp.comp
    (Differentiable.fun_sum fun t _ => (differentiable_apply t).const_mul _)

theorem kpComplexPlaceIntertwiningNormalization :
    KPComplexPlaceIntertwiningNormalizationStatement D c hv U η := by
  intro hA hη s hs hsc w l hl χ hχ d hd f hf hind g
  obtain ⟨k, e, g₀, -, hF, hgap, hprod, hLift⟩ :=
    exists_kpComplexPlaceIntertwiningComparison D c hv U η hA hη s hs hsc w hl χ hχ d hd f hf hind g
  let a := (Pᵥ).component (p g)
  let z (ν : V) := ν + e
  let B (ν : V) := borelIwasawaHeightCharacter ν (p g₀)
  let F := kpComplexPlaceFlatFamily D s g₀ e f
  have hB : Differentiable ℂ B := differentiable_complexPlaceComparisonHeight D g₀
  obtain ⟨H, hH, hHval⟩ := kpComplexIntertwiningNormalization n r (NeZero.pos n) w k F hF a
  have hz : Differentiable ℂ z := differentiable_id.add_const _
  refine ⟨fun ν => B ν * H (z ν), hB.differentiableOn.mul
    (hH.comp hz.differentiableOn (fun ν hν q hq => by
      rw [hgap ⟨q, hq⟩]
      exact hν ⟨q, hq⟩)), ?_⟩
  intro ν hν
  have hregion : z ν ∈ kpComplexIntertwiningRegion w := by
    intro i j hij hji
    let q : I(w) := ⟨(i, j), (mem_permutationInversions_iff r w _).2 ⟨hij, hji⟩⟩
    rw [hgap q]
    exact hν q
  have hint := integrable_kpComplexIntertwiningIntegrand hregion (hF.1 (z ν)) a
  refine ⟨(hint.const_mul (B ν)).congr (Filter.Eventually.of_forall (hLift ν)), ?_⟩
  have hI :
      (∫ x, kpComplexPlaceIntertwiningIntegrand D s w (flatBorelFamily p f ν) g x
        ∂kpComplexCoordinateMeasure (InversionRoot w)) =
        B ν * kpComplexIntertwiningIntegral w (F (z ν)) a := by
    simp_rw [← hLift ν, integral_const_mul, kpComplexIntertwiningIntegral]
    rfl
  change B ν * H (z ν) = _
  rw [hI, hHval (z ν) hregion, hprod]
  ring

omit [TopologicalSpace E] in
/-- The compact orbit of a restricted flat section is contained in the image of
the compact orbit span of the adelic section under flat restriction. -/
theorem kpComplexPlaceFlatFamily_mem_kFiniteVectors
    (s : GeneralLinear r ℂ →* E) (hs : ∀ x, p (s x) = (Pᵥ).inclusion r x)
    {f : E → ℂ} (hf : IsInfiniteCompactFinite p f)
    {g : E} (hg : (Pᵥ).component (p g) = 1) (e z : V) :
    kpComplexPlaceFlatFamily D s g e f z ∈
      kFiniteVectors (Whittaker.rightTranslation ℂ (GeneralLinear r ℂ)) (unitaryCompact ℂ r) := by
  let C := infiniteCompactPreimage p
  let ρ := (Whittaker.rightTranslation ℂ E).comp C.subtype
  let W := FiniteVectors.orbitSpan ρ f
  let : FiniteDimensional ℂ W := hf
  let L : (E → ℂ) →ₗ[ℂ] (GeneralLinear r ℂ → ℂ) :=
    { toFun := fun F => kpComplexPlaceFlatFamily D s g e F z
      map_add' := fun F G => by
        funext x
        simp only [kpComplexPlaceFlatFamily, flatBorelFamily_eq_borelIwasawaHeightCharacter,
          Pi.add_apply, mul_add]
      map_smul' := fun a F => by
        funext x
        simp only [kpComplexPlaceFlatFamily, flatBorelFamily_eq_borelIwasawaHeightCharacter,
          Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  rw [mem_kFiniteVectors_iff]
  apply Submodule.finiteDimensional_of_le (S₂ := W.map L)
  apply Submodule.span_le.mpr
  rintro _ ⟨u, rfl⟩
  let b := g⁻¹ * s u.val * g
  have hp : p b = (Pᵥ).inclusion r u.val := by
    simp only [b, map_mul, map_inv, hs, mul_assoc]
    rw [(Pᵥ).commute_inclusion hg u.val |>.eq, inv_mul_cancel_left]
  have hu := (Pᵥ).inclusion_mem_standardCompact u.property
  have hb : b ∈ C := by
    change p b ∈ (standardInfiniteCompact K r).map (AdelicGL.ofInfinite K r).toMonoidHom
    refine ⟨AdelicGL.infinite K r (p b), ?_, ?_⟩
    · rw [hp]
      exact ((PrimitiveAdelicHeight.mem_standardCompact_iff K r _).mp hu).1
    · apply AdelicGL.ext_infinite_finite
      · exact AdelicGL.infinite_ofInfinite K r _
      · change AdelicGL.finite K r (AdelicGL.ofInfinite K r (AdelicGL.infinite K r (p b))) =
          AdelicGL.finite K r (p b)
        rw [AdelicGL.finite_ofInfinite, hp, (Pᵥ).finite_inclusion]
  refine ⟨ρ ⟨b, hb⟩ f, FiniteVectors.action_mem_orbitSpan ρ ⟨b, hb⟩ f, ?_⟩
  funext x
  have hxb : s x * g * b = s (x * u.val) * g := by
    rw [map_mul]
    dsimp [b]
    group
  have hbstd : p b ∈ PrimitiveAdelicHeight.standardCompact K r := by
    rw [hp]
    exact hu
  have heq := congrFun
    (flatBorelFamily_comp_right_of_mem_standardCompact p (z - e) f (h := b) hbstd)
    (s x * g)
  change (borelIwasawaHeightCharacter (z - e) (p g))⁻¹ *
      flatBorelFamily p (fun y => f (y * b)) (z - e) (s x * g) =
    (borelIwasawaHeightCharacter (z - e) (p g))⁻¹ *
      flatBorelFamily p f (z - e) (s (x * u.val) * g)
  rw [heq, hxb]

/-- At a split complex place the root-power Tate factors give entire regularization
for a compact-finite adelic section. -/
theorem kpComplexPlaceIntertwiningEntire
    (hA : ∀ a : A, a ^ n = 1) (hη : Continuous η)
    (s : GeneralLinear r ℂ →* E) (hs : ∀ x, p (s x) = (Pᵥ).inclusion r x)
    (hsc : Continuous s) (w : Equiv.Perm (Fin r)) {l : Fin r → ℝ}
    (hl : IsKPEisensteinExponent D c η l) (χ : I(w) → HeckeCharacter K)
    (hχ : ∀ q : I(w), IsKPRootPowerHeckeCharacter D c η q.val.1 q.val.2 (χ q))
    (d : I(w) → ComplexCharacterData)
    (hd : ∀ q : I(w), IsComplexCharacterPresentation hv ((χ q).infiniteComponent v) (d q))
    (f : E → ℂ) (hf : IsArchimedeanSmooth p f)
    (hind : ∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν η) (flatBorelFamily p f ν))
    (hK : IsInfiniteCompactFinite p f)
    (g : E) :
    ∃ H : V → ℂ, Differentiable ℂ H ∧
      ∀ ν : V, (∀ q : I(w), l q.val.2 + (ν q.val.2).re < l q.val.1 + (ν q.val.1).re) →
        let J := kpComplexPlaceIntertwiningIntegrand D s w (flatBorelFamily p f ν) g
        let μ := kpComplexCoordinateMeasure (InversionRoot w)
        Integrable J μ ∧
          H ν = (∏ q : I(w), (d q).lFactor.denominator (n * (ν q.val.1 - ν q.val.2))) *
            ∫ x, J x ∂μ := by
  obtain ⟨k, e, g₀, hg₀, hF, hgap, hprod, hLift⟩ :=
    exists_kpComplexPlaceIntertwiningComparison D c hv U η hA hη s hs hsc w hl χ hχ d hd f hf hind g
  let a := (Pᵥ).component (p g)
  let B (ν : V) := borelIwasawaHeightCharacter ν (p g₀)
  let F := kpComplexPlaceFlatFamily D s g₀ e f
  obtain ⟨H, hH, hHval⟩ := kpComplexIntertwiningEntire n r w k F hF
    (kpComplexPlaceFlatFamily_mem_kFiniteVectors D hv s hs hK hg₀ e) a
  refine ⟨fun ν => B ν * H (ν + e), (differentiable_complexPlaceComparisonHeight D g₀).mul
    (hH.comp (differentiable_id.add_const e)), ?_⟩
  intro ν hν
  have hregion : ν + e ∈ kpComplexIntertwiningRegion w := by
    intro i j hij hji
    let q : I(w) := ⟨(i, j), (mem_permutationInversions_iff r w _).2 ⟨hij, hji⟩⟩
    rw [hgap q]
    exact sub_pos.mpr (hν q)
  obtain ⟨hint, hval⟩ := hHval (ν + e) hregion
  refine ⟨(hint.const_mul (B ν)).congr (Filter.Eventually.of_forall (hLift ν)), ?_⟩
  have hI :
      (∫ x, kpComplexPlaceIntertwiningIntegrand D s w (flatBorelFamily p f ν) g x
        ∂kpComplexCoordinateMeasure (InversionRoot w)) =
        B ν * kpComplexIntertwiningIntegral w (F (ν + e)) a := by
    simp_rw [← hLift ν, integral_const_mul, kpComplexIntertwiningIntegral]
    rfl
  change B ν * H (ν + e) = _
  rw [hI, hval, hprod]
  ring

end Langlands.KazhdanPatterson
