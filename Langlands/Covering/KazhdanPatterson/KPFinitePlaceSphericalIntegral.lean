import Langlands.Covering.KazhdanPatterson.KPFinitePlaceIntertwiningIntegralComparison
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceUnramifiedHeight
import Langlands.Covering.KazhdanPatterson.KPLaurentIntertwinerFamilies
import Langlands.Covering.KazhdanPatterson.KPIntegralIwasawa
import Langlands.Covering.KazhdanPatterson.KPSimpleCompositeScalar
import Langlands.Covering.KazhdanPatterson.KPSphericalIntertwinerProof

/-! # The finite-place spherical intertwining integral in adelic coordinates -/

noncomputable section

set_option autoImplicit false
set_option maxRecDepth 2000

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear Langlands.KTheory
open Langlands.Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u uA

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}
  {A : Type uA} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1) (v : FinitePlace K)

set_option hygiene false in
local notation "q" => (Sum.inl v : KTheory.NumberFieldPlace K)

set_option hygiene false in
local notation "Fv" => AbsoluteValue.Completion (NumberField.HeightOneSpectrum.adicAbv K v)

set_option hygiene false in
local notation "hUniformizer" => kpFiniteUniformizer_isUniformizingElement v

variable (C : CentralTwoCocycle (GeneralLinear (m + 1) Fv) (rootsOfUnity n Fv))
  (hn : (n : Fv) ≠ 0) (B : LocalSplitData (projection C))
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fv)}
  (P : KPPrincipalSeriesCharacter C B ε)
  (e : (D.localCocycle q).Extension ≃* C.Extension)

set_option maxHeartbeats 2000000 in
/-- Transport a flat finite-place factor whose initial value is a pulled-back scalar
section to the scalar integral in the corresponding unramified twist. -/
theorem kpFinitePlaceIntertwiningIntegral_of_scalarValue
    (he : ∀ y, projection C (e y) = projection (D.localCocycle q) y)
    (μ : @Measure Fv (borel _)) (hμ : letI : MeasurableSpace Fv := borel _; μ.IsAddHaarMeasure)
    (ν : Fin (m + 1) → ℂ) (w : Equiv.Perm (Fin (m + 1))) (a x : D.RestrictedLocalCovers)
    (hg : projection C ((e (a q))⁻¹) = permutation (m + 1) Fv w)
    (f : letI := B.topology; (P.principalSeries hn).obj) :
    letI : MeasurableSpace Fv := borel _
    let g := (e (a q))⁻¹
    let z : Fin (m + 1) → ℂˣ := fun i => kpFiniteHeightParameter v (ν i)
    let Pν := KPPrincipalSeriesCharacter.unramifiedTwist (r := (m + 1)) hUniformizer C B P z
    let fν := P.unramifiedSectionEquiv (s := m) hUniformizer hn z f
    let Φ := fun y => P.scalarValue hn f (e y)
    let F := kpIntertwiningLocalFactor D hA ν w a x q Φ
    let G := fun t : kpIntertwiningSubgroup C B hn g =>
      Pν.scalarValue hn fν (g⁻¹ * t.val * e (x q))
    let μ₀ := Measure.pi fun _ : permutationInversions (m + 1) w⁻¹ => μ
    let μ₁ := kpInversionMeasure (m := m) (w := w) (g := g) B hn hg μ
    (Integrable F μ₀ ↔ Integrable G μ₁) ∧ (∫ y, F y ∂μ₀) = ∫ t, G t ∂μ₁ := by
  let : MeasurableSpace Fv := borel _
  intro g z Pν fν Φ F G μ₀ μ₁
  have hΦ (y : (D.localCocycle q).Extension) :
      kpLocalHeightCharacter D ν q y * Φ y = Pν.scalarValue hn fν (e y) := by
    change kpLocalHeightCharacter D ν q y * P.scalarValue hn f (e y) =
      (KPPrincipalSeriesCharacter.unramifiedTwist hUniformizer C B P z).scalarValue hn
        (P.unramifiedSectionEquiv hUniformizer hn z f) (e y)
    rw [kpFinitePlaceUnramifiedHeight v D ν y,
      P.unramifiedSectionEquiv_scalarValue hUniformizer hn z f (e y), kpUnramifiedMultiplier, he]
    rfl
  exact kpFinitePlaceIntertwiningIntegralComparison D hA v C hn B e he μ hμ ν w a x hg
    Φ (Pν.scalarValue hn fν) hΦ

variable (H : Fvˣ →* Fvˣ →* rootsOfUnity n Fv) (c : ℤ)
  (hC : ∀ b : rootsOfUnity n Fv, b ^ n = 1)
  (hσ : ∀ t u : Fin (m + 1) → Fvˣ, C (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

set_option maxHeartbeats 2000000 in
/-- In the local convergence chamber the finite-place factor of the flat integral on a
normalized spherical vector is the spherical scalar for the twisted root characters. -/
def KPFinitePlaceSphericalIntegralStatement : Prop :=
  letI := B.topology
  letI : MeasurableSpace Fv := borel _
  (∀ y, projection C (e y) = projection (D.localCocycle q) y) →
  IsKPNormalizedIntegralSplitData C B hn →
  (∀ u b : Fvˣ, u ∈ FML.unitGroup Fv → b ∈ FML.unitGroup Fv → H u b = 1) →
  (∀ (a : Fvˣ) (j : ℤ), FML.ord Fv (a : Fv) = j → ¬ (n : ℤ) ∣ j →
    ∃ u ∈ FML.unitGroup Fv, H u a ≠ 1) →
  ∀ (μ : Measure Fv), μ.IsAddHaarMeasure →
  ∀ (ν : Fin (m + 1) → ℂ) (w : Equiv.Perm (Fin (m + 1))) (a x : D.RestrictedLocalCovers),
    let g := (e (a q))⁻¹
    projection C g = permutation (m + 1) Fv w →
    g ∈ B.lift.range → e (x q) ∈ B.lift.range →
    let z : Fin (m + 1) → ℂˣ := fun i => kpFiniteHeightParameter v (ν i)
    let Pν := KPPrincipalSeriesCharacter.unramifiedTwist (r := (m + 1)) hUniformizer C B P z
    Pν.IsCanonicalTame C B c →
    IsKPUnramifiedCentralCharacter C H c hC hσ Pν.centralCharacter →
    let χ : Fin (m + 1) → Fin (m + 1) → Fvˣ →* ℂˣ :=
      kpRootPowerCharacter (r := (m + 1)) C H c n hC hσ Pν.centralCharacter
    (∀ ij ∈ permutationInversions (m + 1) w, ‖(χ ij.1 ij.2 (kpFiniteUniformizer v) : ℂ)‖ < 1) →
    ∀ f ∈ fixedVectors (P.principalSeries hn).obj.representation B.lift.range,
      P.scalarValue hn f 1 = 1 →
      let Φ := fun y => P.scalarValue hn f (e y)
      let F := kpIntertwiningLocalFactor D hA ν w a x q Φ
      let μ₀ := Measure.pi fun _ : permutationInversions (m + 1) w⁻¹ => μ
      Integrable F μ₀ ∧ (∫ y, F y ∂μ₀) =
        kpSphericalIntertwiningScalar (kpFiniteUniformizer v)
          (μ (FML.ringOfIntegers Fv : Set Fv)).toReal w χ

set_option maxHeartbeats 2000000 in
theorem kpFinitePlaceSphericalIntegral :
    KPFinitePlaceSphericalIntegralStatement D hA v C hn B P e H c hC hσ := by
  let := B.topology
  let : MeasurableSpace Fv := borel _
  intro he hB hunit htest μ hμ ν w a x g hg hgK hxK z Pν hP hunr χ hroot f hf hf₀ Φ F μ₀
  let fν := P.unramifiedSectionEquiv hUniformizer hn z f
  have hright (y : C.Extension) {k : C.Extension} (hk : k ∈ B.lift.range) :
      Pν.scalarValue hn fν (y * k) = Pν.scalarValue hn fν y := by
    have hk' : projection C k ∈ Conductor.integralSubgroup (ValuativeRel.valuation Fv).integer m := by
      obtain ⟨b, hb'⟩ := hk
      rw [← hb', B.projects, Conductor.mem_integralSubgroup]
      have hb : b.val ∈ B.base.toSubgroup := b.property
      rw [hB.1] at hb
      exact hb
    exact P.unramifiedSectionEquiv_scalarValue_mul_integral hUniformizer hn z f y k hk'
      (P.scalarValue_mul_of_mem_fixedVectors hn hf y hk)
  have hfν : fν ∈ fixedVectors (Pν.principalSeries hn).obj.representation B.lift.range := by
    apply (Representation.mem_invariants _ fν).mpr
    intro k
    apply Pν.scalarValue_injective hn
    funext y
    exact (Pν.scalarValue_action hn k.val y fν).trans (hright y k.property)
  have hfν₀ : Pν.scalarValue hn fν 1 = 1 := by
    rw [P.unramifiedSectionEquiv_scalarValue hUniformizer hn z f 1, kpUnramifiedMultiplier, map_one,
      kpUnramifiedIwasawaMultiplier_one, Units.val_one, one_mul, hf₀]
  have hπ := ord_eq_one_of_isUniformizingElement hUniformizer
  have hchamber : Pν.PowerRootCondition hn (kpFiniteUniformizer v) w :=
    Pν.powerRootCondition_of_norm hn H c hC hσ fun i j hij hw =>
      hroot (i, j) ((mem_permutationInversions_iff _ _ _).mpr ⟨hij, hw⟩)
  obtain ⟨J, hJ⟩ := exists_hasKPIntertwiningIntegral_coordinate hn μ hμ hπ _ w rfl Pν g hg hchamber
  have hcmp := kpFinitePlaceIntertwiningIntegral_of_scalarValue D hA v C hn B P e
    he μ hμ ν w a x hg f
  have heval := hJ fν (e (x q))
  have hone := scalarValue_one_of_hasKPIntertwiningIntegral_spherical hn hB H hC hσ hunit htest
    hπ μ hμ _ w rfl Pν hP g hg hgK hroot J hJ fν hfν
  have hχ (i j : Fin (m + 1)) (u : Fvˣ) (hu : u ∈ FML.unitGroup Fv) : χ i j u = 1 :=
    hunr _ (kpRootDiagonal_mem_unitGroup i j hu)
  have hJx := KPPrincipalSeriesCharacter.scalarValue_intertwiner_mul hn J fν
    (e (x q)) (fun y => hright y hxK) 1
  rw [one_mul] at hJx
  refine ⟨hcmp.1.mpr heval.1, ?_⟩
  rw [kpSphericalIntertwiningScalar_eq_prod hπ _ w χ hχ]
  exact hcmp.2.trans (heval.2.symm.trans (hJx.trans (by rw [hone, hfν₀, mul_one])))

end Langlands.KazhdanPatterson
