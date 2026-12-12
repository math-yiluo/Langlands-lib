import Langlands.Covering.KazhdanPatterson.KPSelectedArchimedeanCoordinates
import Langlands.Covering.KazhdanPatterson.KPSelectedSliceLaws
import Langlands.Covering.KazhdanPatterson.KPRealCoveredIntertwiningEntire
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceIntertwiningNormalization
import Langlands.Global.Factors.HeckeCompletedLFunctionTwist

/-! # Entire archimedean integrals of selected slices -/

noncomputable section

open Function MeasureTheory NumberField Langlands.KTheory Langlands.GeneralLinear Langlands.Global
open Langlands.Covering.GenuineAutomorphic Langlands.Archimedean HeckeFunctionalEquation
open Langlands.LocalFactor.Archimedean
open Langlands.Global.AdelicGindikinKarpelevich (inversionEquiv)
open scoped Classical RestrictedProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1)

set_option hygiene false in
local notation "r" => (m + 1)
set_option hygiene false in
local notation "p" => kpNumberFieldAdelicProjection D
set_option hygiene false in
local notation "G" => D.cocycle.Extension
set_option hygiene false in
local notation "V" => KTheory.NumberFieldPlace K
set_option hygiene false in
local notation "E" q:max => (D.localCocycle q).Extension
set_option hygiene false in
local notation "I(" w ")" => ↥(permutationInversions r w)
set_option hygiene false in
local notation "Par" => (Fin r → ℂ)
set_option hygiene false in
local notation "Weyl" => Equiv.Perm (Fin r)

section Real

variable {v₀ : NumberField.InfinitePlace K} (hv : v₀.IsReal)
  (χ : Fin r → Fin r → HeckeCharacter K)

private def kpSelectedInputInversion (w : Weyl) : InversionRoot w ≃ I(w) where
  toFun a := ⟨(w⁻¹ a.val.2, w⁻¹ a.val.1), (mem_permutationInversions_iff r w _).2
    ⟨a.property.2, by simpa [Equiv.Perm.inv_def] using a.property.1⟩⟩
  invFun a := ⟨(w a.val.2, w a.val.1), ⟨((mem_permutationInversions_iff r w _).1 a.property).2,
      by simpa [Equiv.Perm.inv_def] using ((mem_permutationInversions_iff r w _).1 a.property).1⟩⟩
  left_inv a := Subtype.ext (by simp [Equiv.Perm.inv_def])
  right_inv a := Subtype.ext (by simp [Equiv.Perm.inv_def])

omit [NeZero n] in
/-- The real product in integration-root order equals the product in input-root
order for any presentation of the same local Hecke characters. -/
theorem kpSelectedRealDenominator (w : Weyl) (d : I(w) → RealCharacterData)
    (hd : ∀ q : I(w), IsRealCharacterPresentation hv ((χ q.val.1 q.val.2).infiniteComponent v₀) (d q))
    (ν : Par) :
    kpRealCoveredWeylDenominator (n := n) hv χ w ν =
      ∏ q : I(w), (d q).lFactor.denominator ((n : ℂ) * (ν q.val.1 - ν q.val.2)) := by
  unfold kpRealCoveredWeylDenominator
  refine Fintype.prod_equiv (kpSelectedInputInversion w) _ _ fun a => ?_
  let q := kpSelectedInputInversion w a
  let η := (χ q.val.1 q.val.2).infiniteComponent v₀
  let d₀ := realCompletionCharacterData hv η
  change d₀.lFactor.denominator _ = (d q).lFactor.denominator _
  let e := InfinitePlace.Completion.ringEquivRealOfIsReal hv
  have h (x : ℝˣ) : (d₀.character x : ℂ) = (d q).character x := by
    let y := Units.map e.symm.toMonoidHom x
    have hy : Units.map e.toMonoidHom y = x := Units.ext (e.apply_symm_apply _)
    rw [← hy]
    exact congrArg Units.val
      ((isRealCharacterPresentation_realCompletionCharacterData hv η y).trans (hd q y).symm)
  change d₀.lFactor.denominator ((n : ℂ) * (ν q.val.1 - ν q.val.2)) =
    (d q).lFactor.denominator ((n : ℂ) * (ν q.val.1 - ν q.val.2))
  simpa only [add_zero] using realCharacterData_lFactor_denominator_eq_of_twist
    (a := 0) (d := d q) (d' := d₀) (fun x => by simpa only [Complex.cpow_zero, mul_one] using h x)
    ((n : ℂ) * (ν q.val.1 - ν q.val.2))

end Real

section Complex

variable (c : ℤ) {v₀ : NumberField.InfinitePlace K} (hv : v₀.IsComplex)
  [TopologicalSpace G] {σ : RationalGL K r →* G} (U : UnipotentLiftFamily p σ)
  (η : kpPowerCenterPreimage D c →* ℂˣ)

set_option hygiene false in
local notation "P" => ArchimedeanPlaceModel.ofIsComplex hv
set_option hygiene false in
local notation "W" => (P).coveredFactor p
set_option hygiene false in
local notation "π" => (P).coveredFactorProjection p
set_option hygiene false in
local notation "M" => kpPowerCenterPreimage D c

set_option maxHeartbeats 1000000 in
/-- The complex Tate regularization works for an arbitrary inverse Weyl lift
in the covered local factor. -/
theorem kpSelectedComplexCoveredEntire
    (hη : Continuous η) (s : GeneralLinear r ℂ →* G)
    (hsc : Continuous s) (hs : ∀ x, p (s x) = (P).inclusion r x)
    (w : Weyl) (b : W) (hb : π b = (permutation r ℂ w)⁻¹)
    {l : Fin r → ℝ} (hl : IsKPEisensteinExponent D c η l)
    (χ : I(w) → HeckeCharacter K)
    (hχ : ∀ q : I(w), IsKPRootPowerHeckeCharacter D c η q.val.1 q.val.2 (χ q))
    (d : I(w) → ComplexCharacterData)
    (hd : ∀ q, IsComplexCharacterPresentation hv ((χ q).infiniteComponent v₀) (d q))
    (f : G → ℂ) (hf : IsArchimedeanSmooth p f)
    (hind : ∀ ν : Par, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
      (kpEisensteinTwist D c ν η) (flatBorelFamily p f ν))
    (hK : IsInfiniteCompactFinite p f) (g : G) :
    ∃ H : Par → ℂ, Differentiable ℂ H ∧
      ∀ ν : Par, (∀ q : I(w), l q.val.2 + (ν q.val.2).re < l q.val.1 + (ν q.val.1).re) →
        let J := kpCoveredLocalIntertwiningIntegrand (kpSelectedArchimedeanUpperLift D P hA)
          (W).subtype w b (flatBorelFamily p f ν) g
        let μ := kpComplexCoordinateMeasure (InversionRoot w)
        Integrable J μ ∧ H ν =
          (∏ q : I(w), (d q).lFactor.denominator ((n : ℂ) * (ν q.val.1 - ν q.val.2))) *
            ∫ X, J X ∂μ := by
  let j : GeneralLinear r ℂ →* W := s.codRestrict W fun x => ⟨x, (hs x).symm⟩
  have hj (x) : π (j x) = x := by
    change (P).component (p (s x)) = x
    rw [hs, (P).component_inclusion]
  let L := kpSelectedArchimedeanUpperLift D P hA
  let spl := glUpperUnipotentSplitting n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0) π
    ((P).coveredFactorProjection_surjective p (kpNumberFieldAdelicProjection_surjective D))
    ((P).coveredFactorProjection_ker_le_center p (kpNumberFieldAdelicProjection_ker_le_center D))
    ((P).coveredFactorProjection_ker_pow p (kpNumberFieldAdelicProjection_ker_pow D hA))
  have hL : j.comp (upperUnipotent r ℂ).subtype = L := by
    change j.comp (upperUnipotent r ℂ).subtype = spl.default.val
    have hproj (x : upperUnipotent r ℂ) : π ((j.comp (upperUnipotent r ℂ).subtype) x) = x.val :=
      hj x.val
    exact congrArg Subtype.val (spl.uniq ⟨j.comp (upperUnipotent r ℂ).subtype, hproj⟩)
  let w₀ := (permutation r ℂ w)⁻¹
  let δ : M := ⟨b.val * (s w₀)⁻¹, by
    change p (b.val * (s w₀)⁻¹) ∈ kpPowerCenterImage K r n c
    rw [map_mul, map_inv, ← (P).inclusion_coveredFactorProjection p b, hb, hs, mul_inv_cancel]
    exact one_mem _⟩
  let B (ν : Par) := (kpEisensteinTwist D c ν η δ : ℂ) *
    (borelHalfModulus p ⟨δ, kpPowerCenterPreimage_le_borelPreimage D c δ.property⟩ : ℂ)
  have hB : Differentiable ℂ B := by
    unfold B
    simp only [kpEisensteinTwist_apply]
    exact ((differentiable_borelHeightCharacter _).const_mul _).mul_const _
  obtain ⟨H, hH, hval⟩ := kpComplexPlaceIntertwiningEntire D c hv U η
    hA hη s hs hsc w hl χ hχ d hd f hf hind hK g
  refine ⟨fun ν => B ν * H ν, hB.mul hH, fun ν hν => ?_⟩
  obtain ⟨hint, hval⟩ := hval ν hν
  let J := kpComplexPlaceIntertwiningIntegrand D s w (flatBorelFamily p f ν) g
  let J₀ := kpCoveredLocalIntertwiningIntegrand L (W).subtype w b (flatBorelFamily p f ν) g
  have hJ (X : InversionRoot w → ℂ) : J₀ X = B ν * J X := by
    let x := (inversionCoordinates w).symm X
    let u : upperUnipotent r ℂ := ⟨x.val, inversionUnipotent_le_upperUnipotent w x.property⟩
    have he : (b * L u).val * g = δ.val * (s (w₀ * x.val) * g) := by
      rw [← hL, s.map_mul]
      change b.val * s x.val * g = b.val * (s w₀)⁻¹ * (s w₀ * s x.val * g)
      group
    change flatBorelFamily p f ν ((b * L u).val * g) =
      B ν * flatBorelFamily p f ν (s (w₀ * x.val) * g)
    rw [he]
    exact (hind ν).1 δ _
  change Integrable J₀ _ ∧ B ν * H ν =
    _ * ∫ X, J₀ X ∂kpComplexCoordinateMeasure (InversionRoot w)
  refine ⟨(hint.const_mul (B ν)).congr (Filter.Eventually.of_forall fun X => (hJ X).symm), ?_⟩
  rw [funext hJ, integral_const_mul]
  change H ν = _ * ∫ X, J X ∂kpComplexCoordinateMeasure (InversionRoot w) at hval
  rw [hval]
  ring

end Complex

section Transfer

variable {L : Type} [RCLike L] [MeasurableSpace L] [BorelSpace L]
  (P : ArchimedeanPlaceModel K L) (μ : Measure L) [SigmaFinite μ]
  (w : Weyl) (a x : D.RestrictedLocalCovers)
  {S : Finset V} (hq : (Sum.inr P.place : V) ∈ S)
  (φ : (∀ q : S, E q.val) → ℂ)
  (y : ∀ q : S, E q.val)
  {ψ : G → ℂ} {Φ : ∀ q : V, E q → ℂ}
  (hΦ : ∀ q ∉ S, Φ q 1 = 1)
  (hψ : ∀ z : D.RestrictedLocalCovers, ψ (D.coverMap z) =
    φ (fun t => z t.val) * ∏ᶠ t : {t // t ∉ S}, Φ t.val (z t.val))

set_option hygiene false in
local notation "qᵥ" => (Sum.inr P.place : V)
set_option hygiene false in
local notation "Fᵥ" => P.place.Completion

include hΦ hψ in
set_option maxHeartbeats 2300000 in
/-- Transport a covered archimedean continuation to the corresponding selected
slice, retaining its absolute convergence and local denominator. -/
theorem kpSelectedArchimedeanSliceEntire
    (Ω : Set Par) (d : Par → ℂ)
    (H : Par → ℂ) (hH : Differentiable ℂ H)
    (hval : ∀ ν ∈ Ω,
      let J := kpCoveredLocalIntertwiningIntegrand (kpSelectedArchimedeanUpperLift D P hA)
        (P.coveredFactor p).subtype w (kpArchimedeanLocalEmbedding D P (a qᵥ))
        (flatBorelFamily p ψ ν) (D.localEmbedding qᵥ (x qᵥ) * kpSelectedSliceBase D ⟨qᵥ, hq⟩ y)
      let μ₀ := Measure.pi fun _ : InversionRoot w => μ
      Integrable J μ₀ ∧ H ν = d ν * ∫ X, J X ∂μ₀) :
    letI : MeasurableSpace Fᵥ := borel _
    ∃ H₀ : Par → ℂ, Differentiable ℂ H₀ ∧ ∀ ν ∈ Ω,
      let J := kpIntertwiningLocalFactor D hA ν w a x qᵥ (fun z => φ (update y ⟨qᵥ, hq⟩ z))
      let μ₀ := Measure.pi fun _ : I(w⁻¹) => μ.map P.ringEquiv.symm
      Integrable J μ₀ ∧ H₀ ν = d ν * ∫ X, J X ∂μ₀ := by
  let : MeasurableSpace Fᵥ := borel _
  let : BorelSpace Fᵥ := ⟨rfl⟩
  let q : S := ⟨qᵥ, hq⟩
  let b := kpSelectedSliceBase D q y
  let B (ν : Par) := borelIwasawaHeightCharacter (-ν) (p b)
  let e₀ : L ≃ᵢ Fᵥ := ⟨P.ringEquiv.symm.toEquiv, P.isometry_ringEquiv_symm⟩
  let e : L ≃ᵐ Fᵥ := e₀.toHomeomorph.toMeasurableEquiv
  let i := MeasurableEquiv.piCongrLeft (fun _ : I(w⁻¹) => L) (inversionEquiv w)
  let τ := i.trans (MeasurableEquiv.piCongrRight fun _ : I(w⁻¹) => e)
  let μᵥ := μ.map e
  let : SigmaFinite μᵥ := e.sigmaFinite_map
  have hτ : MeasurePreserving τ (Measure.pi fun _ : InversionRoot w => μ)
      (Measure.pi fun _ : I(w⁻¹) => μᵥ) :=
    (measurePreserving_pi _ _ (fun _ => show MeasurePreserving e μ μᵥ from ⟨e.measurable, rfl⟩)).comp
      (measurePreserving_piCongrLeft (fun _ => μ) (inversionEquiv w))
  refine ⟨fun ν => B ν * H ν, (differentiable_kpSelectedHeight_neg (p b)).mul hH,
    fun ν hν => ?_⟩
  obtain ⟨hint, heq⟩ := hval ν hν
  let J := kpCoveredLocalIntertwiningIntegrand (kpSelectedArchimedeanUpperLift D P hA)
    (P.coveredFactor p).subtype w (kpArchimedeanLocalEmbedding D P (a qᵥ))
    (flatBorelFamily p ψ ν) (D.localEmbedding qᵥ (x qᵥ) * b)
  let F : (I(w⁻¹) → Fᵥ) → ℂ :=
    kpIntertwiningLocalFactor D hA ν w a x qᵥ (fun z => φ (update y q z))
  have hF (X : InversionRoot w → L) : F (τ X) = B ν * J X := by
    unfold F kpIntertwiningLocalFactor
    rw [kpSelectedSlice_flat D φ q y hΦ hψ]
    have hl := congrArg Subtype.val (kpSelectedArchimedeanUpperLift_coordinates D P hA w X)
    change (D.localEmbedding qᵥ) (kpLocalUpperUnipotentLift D hA qᵥ
      (borelMatrixUpperUnipotent (weylInversionMatrix w (τ X)))) = _ at hl
    change B ν * flatBorelFamily p ψ ν (D.localEmbedding qᵥ
        (a qᵥ * kpLocalUpperUnipotentLift D hA qᵥ
          (borelMatrixUpperUnipotent (weylInversionMatrix w (τ X))) * x qᵥ) * b) =
      B ν * flatBorelFamily p ψ ν
        (↑(kpArchimedeanLocalEmbedding D P (a qᵥ) * kpSelectedArchimedeanUpperLift D P hA
          ⟨((inversionCoordinates w).symm X).val,
            inversionUnipotent_le_upperUnipotent w ((inversionCoordinates w).symm X).property⟩) *
          (D.localEmbedding qᵥ (x qᵥ) * b))
    rw [map_mul (D.localEmbedding qᵥ), map_mul (D.localEmbedding qᵥ), hl]
    have hb₀ : (kpArchimedeanLocalEmbedding D P (a qᵥ)).val =
        D.localEmbedding qᵥ (a qᵥ) := rfl
    simp only [Subgroup.coe_mul, hb₀, mul_assoc]
  have hF₀ : F ∘ τ = fun X => B ν * J X := funext hF
  change Integrable F (Measure.pi fun _ : I(w⁻¹) => μᵥ) ∧ B ν * H ν =
    d ν * ∫ X, F X ∂(Measure.pi fun _ : I(w⁻¹) => μᵥ)
  refine ⟨(hτ.integrable_comp_emb τ.measurableEmbedding).mp (by
    rw [hF₀]
    exact hint.const_mul (B ν)), ?_⟩
  rw [← hτ.integral_comp' F, show (fun X => F (τ X)) = _ from hF₀, integral_const_mul]
  change H ν = d ν * ∫ X, J X ∂(Measure.pi fun _ : InversionRoot w => μ) at heq
  rw [heq]
  ring

end Transfer

end Langlands.KazhdanPatterson
