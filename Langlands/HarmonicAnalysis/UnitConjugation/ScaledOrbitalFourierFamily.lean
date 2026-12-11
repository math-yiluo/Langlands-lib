import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.HarmonicAnalysis.UnitConjugation.FourierDilationDensity
import Langlands.HarmonicAnalysis.UnitConjugation.FourierRegularityReduction
import Langlands.HarmonicAnalysis.UnitConjugation.NormalizedFourierFamily
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalFourierRegularityProof
import Langlands.HarmonicAnalysis.UnitConjugation.SliceDiscriminantFactor

/-! # Uniform Fourier expansions for normalized scalar families of regular orbitals -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function MeasureTheory QuotientIntegration Set
open FourierRegularityReduction

universe u v

variable {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A]

private theorem conjugationCentralizer_dilate (s : Fˣ) (x : A) :
    conjugationCentralizer ((s : F) • x) = conjugationCentralizer x := by
  ext g
  simp only [mem_conjugationCentralizer_iff, mul_smul_comm, smul_mul_assoc]
  exact (smul_right_injective A (Units.ne_zero s)).eq_iff

private theorem cartanOrbitalPoint_dilate (x : A)
    (hC : ∀ a b : Subalgebra.centralizer F ({x} : Set A), a * b = b * a)
    (s : Fˣ) (q : LeftQuotient (conjugationCentralizer x)) :
    cartanOrbitalPoint F x hC
      (q, (s : F) • ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩) =
      (s : F) • cartanOrbitalPoint F x hC
        (q, ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩) := by
  induction q using Quotient.inductionOn with
  | h g =>
    change cartanOrbitalPoint F x hC (leftQuotientMap _ g, _) =
      (s : F) • cartanOrbitalPoint F x hC (leftQuotientMap _ g, _)
    simp only [cartanOrbitalPoint_mk, Subalgebra.coe_smul, mul_smul_comm, smul_mul_assoc]

variable [TopologicalSpace A]

private def leftQuotientCongr {H J : Subgroup Aˣ} (e : H = J) :
    LeftQuotient H ≃ₜ LeftQuotient J := by
  subst J
  exact Homeomorph.refl _

private theorem leftQuotientCongr_mk {H J : Subgroup Aˣ} (e : H = J) (g : Aˣ) :
    leftQuotientCongr e (leftQuotientMap H g) = leftQuotientMap J g := by
  subst J
  rfl

variable [FiniteDimensional F A] [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [ContinuousConstSMul F A] (x : A)
  [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
  [BorelSpace (LeftQuotient (conjugationCentralizer x))]
  (ν : Measure (LeftQuotient (conjugationCentralizer x)))
  (hconv : OrbitalIntegralConverges x ν)

/-- Dilation of a regular orbital distribution is a regular orbital distribution at the
dilated point, with the original Haar and quotient measures transported by the stabilizer
equality. -/
theorem dilateDistribution_mem_regularOrbitals (hx : x ∈ regularSet F A) (s : Fˣ)
    (μG : Measure Aˣ) [μG.IsHaarMeasure] (μH : Measure (conjugationCentralizer x))
    [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
    (hν : IsCompatible (conjugationCentralizer x) μG μH ν) :
    dilateDistribution s (orbitalDistribution x ν hconv) ∈
      regularOrbitals F ({(s : F) • x} : Set A) := by
  let y := (s : F) • x
  let H := conjugationCentralizer x
  let J := conjugationCentralizer y
  have hHJ : H = J := (conjugationCentralizer_dilate s x).symm
  let e := ContinuousMulEquiv.refl Aˣ
  let eH := subgroupContinuousMulEquiv e H J fun g => by
    change g ∈ J ↔ g ∈ H
    rw [hHJ]
  let eQ := leftQuotientCongr hHJ
  let : MeasurableSpace (LeftQuotient J) := borel _
  let : BorelSpace (LeftQuotient J) := ⟨rfl⟩
  let μJ := μH.map eH
  let νJ := ν.map eQ
  have : μJ.IsHaarMeasure := eH.isHaarMeasure_map μH
  have : μJ.IsMulRightInvariant := isMulRightInvariant_map eH μH
  have hνJ : IsCompatible J μG μJ νJ := by
    have h := isCompatible_map_equiv e H J eH (fun _ => rfl) eQ
      (leftQuotientCongr_mk hHJ) μG μH ν hν
    rw [show (e : Aˣ → Aˣ) = id from rfl, Measure.map_id] at h
    exact h
  have hIntegrand (f : SchwartzBruhat A) (q : LeftQuotient H) :
      orbitalIntegrand y f (eQ q) = orbitalIntegrand x (scalarDilation s⁻¹ f) q := by
    induction q using Quotient.inductionOn with
    | h g =>
      change orbitalIntegrand y f (eQ (leftQuotientMap H g)) = _
      rw [show eQ (leftQuotientMap H g) = leftQuotientMap J g from leftQuotientCongr_mk hHJ g]
      change orbitalIntegrand y f (Quotient.mk _ g) =
        orbitalIntegrand x (scalarDilation s⁻¹ f) (Quotient.mk _ g)
      simp only [orbitalIntegrand_mk, scalarDilation_apply, inv_inv, Units.smul_def, y,
        mul_smul_comm, smul_mul_assoc]
  have hyConv : OrbitalIntegralConverges y νJ := by
    intro f
    apply (integrable_map_equiv eQ.toMeasurableEquiv _).2
    change Integrable (fun q => orbitalIntegrand y f (eQ q)) ν
    simp_rw [hIntegrand]
    exact hconv (scalarDilation s⁻¹ f)
  refine ⟨y, (smul_mem_regularSet_iff (Units.ne_zero s) x).2 hx, rfl,
    inferInstance, inferInstance, μG, inferInstance, μJ, inferInstance, inferInstance,
    νJ, hνJ, hyConv, ?_⟩
  ext f
  rw [dilateDistribution_apply, orbitalDistribution_apply, orbitalDistribution_apply]
  symm
  rw [show νJ = ν.map eQ.toMeasurableEquiv from rfl, integral_map_equiv]
  exact integral_congr_ae (Filter.Eventually.of_forall (hIntegrand f))

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  [IsSemisimpleRing A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A]

local notation "w" => adjointEtaWeight F

/-- The orbital distribution through `s • x`, multiplied by its discriminant weight,
on the quotient Haar normalization transported from `x`. -/
def normalizedDilatedOrbital (s : Fˣ) : Distribution A :=
  w ((s : F) • x) • dilateDistribution s (orbitalDistribution x ν hconv)

/-- Normalized regular orbital Fourier distributions along a compact scalar family
have uniformly bounded coefficients on any fixed compact test region. -/
def ScaledOrbitalFourierExpansionStatement
    {F : Type u} [Field F] {A : Type v} [Ring A] [Algebra F A] [TopologicalSpace A]
    [FiniteDimensional F A] [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
    [ContinuousConstSMul F A] (x : A) [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    [BorelSpace (LeftQuotient (conjugationCentralizer x))]
    (ν : Measure (LeftQuotient (conjugationCentralizer x))) (hconv : OrbitalIntegralConverges x ν)
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
    [IsSemisimpleRing A] [IsModuleTopology F A] [MeasurableSpace A] [BorelSpace A] (μG : Measure Aˣ)
    (μH : Measure (conjugationCentralizer x)) [μH.IsMulRightInvariant]
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A) (hs : B.IsSymm)
    (hn : B.Nondegenerate) (μ : AdditiveHaarMeasure A) (S : Set F) (K : Set A) : Prop :=
  x ∈ regularSet F A → μG.IsHaarMeasure → μH.IsHaarMeasure →
  IsCompatible (conjugationCentralizer x) μG μH ν →
  IsCompact S → IsCompact K →
  ∃ (n : ℕ) (j : Fin n → {s : Fˣ // (s : F) ∈ S})
    (a : {s : Fˣ // (s : F) ∈ S} → Fin n → ℂ) (M : ℝ),
    0 ≤ M ∧ (∀ s k, ‖a s k‖ ≤ M) ∧
      ∀ s (f : SchwartzBruhat A), support (f : A → ℂ) ⊆ K →
        distributionFourier ψ hs hn μ (normalizedDilatedOrbital x ν hconv s.val) f =
          ∑ k, a s k * distributionFourier ψ hs hn μ
            (normalizedDilatedOrbital x ν hconv (j k).val) f

theorem exists_scaled_orbital_fourier_expansion
    (μG : Measure Aˣ)
    (μH : Measure (conjugationCentralizer x)) [μH.IsMulRightInvariant]
    (ψ : UnitaryAdditiveCharacter F) (B : LinearMap.BilinForm F A)
    (hs : B.IsSymm) (hn : B.Nondegenerate) (μ : AdditiveHaarMeasure A)
    (S : Set F) (K : Set A) :
    ScaledOrbitalFourierExpansionStatement x ν hconv μG μH ψ B hs hn μ S K := by
  intro hx _ _ hν hS hK
  let I := {s : Fˣ // (s : F) ∈ S}
  let T (s : I) := normalizedDilatedOrbital x ν hconv s.val
  let Ω := (fun t : F => t • x) '' S
  have hΩ : IsCompact Ω :=
    hS.image (IsModuleTopology.continuous_of_linearMap (LinearMap.toSpanSingleton F A x))
  apply exists_uniform_fourier_expansion F A ψ B hs hn μ Ω K hΩ hK T
  · intro s
    obtain ⟨y, hy, hyS, _, _, μG', _, μH', _, _, ν', hν', hconv', he⟩ :=
      dilateDistribution_mem_regularOrbitals x ν hconv hx s.val μG μH hν
    rw [Set.mem_singleton_iff] at hyS
    have hD := orbitalDistribution_mem_invariantSupportedIn_of_isCompatible y μG' μH' ν' hν' hconv'
    have hSub : ({y} : Set A) ⊆ Ω := by
      rw [singleton_subset_iff, hyS]
      exact ⟨s.val, s.property, rfl⟩
    have hDΩ : orbitalDistribution y ν' hconv' ∈ invariantSupportedIn Ω :=
      ⟨hD.1, fun f hf => hD.2 f (fun z hz => hf z (closure_mono (conjugationSaturation_mono hSub) hz))⟩
    change w ((s.val : F) • x) • dilateDistribution s.val (orbitalDistribution x ν hconv) ∈ _
    rw [he]
    exact Submodule.smul_mem _ _ hDΩ
  · intro f
    let C := Subalgebra.centralizer F ({x} : Set A)
    let xC : C := ⟨x, (IdempotentCentralizer.mem_centralizer_singleton_iff F).2 rfl⟩
    have hC : ∀ a b : C, a * b = b * a := (regularCentralizerStructure F A x hx).2.2.1
    obtain ⟨c, _, hc⟩ := normalizedCartanOrbitalBound F A x hx hC μG μH ν hν f
    refine ⟨c, fun s => ?_⟩
    let y : C := (s.val : F) • xC
    have hy : (y : A) ∈ regularSet F A := (smul_mem_regularSet_iff (Units.ne_zero s.val) x).2 hx
    have hEq (q : LeftQuotient (conjugationCentralizer x)) :
        orbitalIntegrand x (scalarDilation s.val⁻¹ f) q = f (cartanOrbitalPoint F x hC (q, y)) := by
      rw [show cartanOrbitalPoint F x hC (q, y) = (s.val : F) •
        cartanOrbitalPoint F x hC (q, xC) from cartanOrbitalPoint_dilate x hC s.val q]
      induction q using Quotient.inductionOn with
      | h g =>
        change orbitalIntegrand x (scalarDilation s.val⁻¹ f) (Quotient.mk _ g) =
          f ((s.val : F) • cartanOrbitalPoint F x hC (leftQuotientMap _ g, xC))
        simp only [orbitalIntegrand_mk, cartanOrbitalPoint_mk, xC, scalarDilation_apply,
          inv_inv, Units.smul_def]
    change ‖normalizedDilatedOrbital x ν hconv s.val f‖ ≤ c
    rw [normalizedDilatedOrbital, LinearMap.smul_apply, norm_smul, Real.norm_of_nonneg
      (adjointEtaWeight_nonneg F _), dilateDistribution_apply, orbitalDistribution_apply]
    simp_rw [hEq]
    exact hc y hy

end Langlands.HarmonicAnalysis.UnitConjugation
