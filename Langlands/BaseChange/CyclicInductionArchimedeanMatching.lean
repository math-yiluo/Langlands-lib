import Langlands.BaseChange.ArchimedeanParabolicOrbitalDescent
import Langlands.BaseChange.ConcordanceRingEquiv
import Langlands.BaseChange.ConjugationBoxOrbitalIntegral
import Langlands.BaseChange.CyclicInductionSplitFactor
import Langlands.BaseChange.WeightedOrbitalEquiv
import Langlands.Group.GL.FiniteProductCartan
import Langlands.Global.Factors.RelativeWeilAssemblyCharacters
import Langlands.Representation.Unitary.CentralQuotientForm
import Langlands.TraceFormula.CyclicInductionAdelicDetCharacter
import Mathlib.RingTheory.Complex

/-! # Cyclic induction matching through a split archimedean Levi -/

noncomputable section

open MeasureTheory
open scoped CompactlySupported

namespace Langlands.BaseChange

open Langlands.GeneralLinear Langlands.JacquetLanglands Langlands.QuotientIntegration
  Langlands.TraceFormula WeightedOrbitalEquiv Module

universe u v w

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {F : Type u} [Field F] [TopologicalSpace F] [instFTopologicalRing : IsTopologicalRing F]
  {E : Type v} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  {A : Type w} [NormedField A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] {m d : ℕ}

local notation "G" => GeneralLinear (m * d) F
local notation "H" => GeneralLinear m E
local notation "Gₐ" => GeneralLinear (m * d) A

variable [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
  [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
  [MeasurableSpace (GeneralLinear (m * d) A)] [BorelSpace (GeneralLinear (m * d) A)]

section Descent

variable
  {B : BlockShape (m * d)} [MeasurableSpace (B.Levi A)] [BorelSpace (B.Levi A)]

omit [Algebra F E] in
set_option maxHeartbeats 1300000 in
private theorem splitMatching_of_archimedeanDescent
    (ι : H →* G) (ω : G →* Circle) (Δ : H → ℂ) (hω : ∀ g, ω g = 1)
    (eG : G ≃ₜ* Gₐ) (eH : H ≃ₜ* B.Levi A)
    (hEmb : ∀ γ, eG (ι γ) = B.leviEmbedding A (eH γ))
    (hReg : ∀ γ, IsRegularSemisimple (ι γ) → IsRegularSemisimple (eG (ι γ)))
    (hΔ : ∀ γ, IsRegularSemisimple (ι γ) → Δ γ =
      (Real.sqrt |Algebra.norm ℝ (relativeParabolicDiscriminant B A (eH γ))| : ℂ))
    (μG : Measure G) (μH : Measure H)
    (hDescent : ArchimedeanParabolicOrbitalDescentStatement B (μG.map eG) (μH.map eH))
    (φ : C_c(G, ℂ)) :
    ∃ f : C_c(H, ℂ), AreWeightedTransferMatching ι ω Δ μG μH φ f := by
  obtain ⟨T, hT⟩ := hDescent
  let φ' := φ.comp eG.symm.toHomeomorph.toCocompactMap
  let f' := T φ'
  refine ⟨f'.comp eH.toHomeomorph.toCocompactMap, ?_⟩
  intro γ hγ μTH _ _ μTG _ _ νH νG hνH hνG hμ
  let σH := centralizerEquiv eH γ
  let σG := centralizerEquiv eG (ι γ)
  let μA := μTH.map σH
  let μB := μTG.map σG
  let νA := νH.map (quotientEquiv eH γ)
  let νB := νG.map (quotientEquiv eG (ι γ))
  let : μA.IsHaarMeasure := σH.isHaarMeasure_map μTH
  let : μB.IsHaarMeasure := σG.isHaarMeasure_map μTG
  let : μA.IsMulRightInvariant := isMulRightInvariant_map σH μTH
  let : μB.IsMulRightInvariant := isMulRightInvariant_map σG μTG
  let M := B.Levi A
  have hι : Continuous ι := by
    have heq : (ι : H → G) = eG.symm ∘ B.leviEmbedding A ∘ eH := by
      funext y
      change ι y = eG.symm (B.leviEmbedding A (eH y))
      rw [← hEmb, eG.symm_apply_apply]
    rw [heq]
    exact eG.symm.continuous.comp ((B.leviEmbeddingContinuous A).continuous.comp eH.continuous)
  have hmap : μA.map (fun x : twistedCentralizer (MonoidHom.id M) (eH γ) =>
        B.leviEmbedding A x.val) =
      μB.map (fun x : glCentralizer (eG (ι γ)) => x.val) := by
    have hm : Measurable (fun x : twistedCentralizer (MonoidHom.id M) (eH γ) =>
        B.leviEmbedding A x.val) :=
      (B.leviEmbeddingContinuous A).continuous.measurable.comp measurable_subtype_coe
    have hn : Measurable (fun x : glCentralizer (eG (ι γ)) => x.val) := measurable_subtype_coe
    have heH : Measurable (σH : _ → _) := σH.continuous.measurable
    have heG : Measurable (σG : _ → _) := σG.continuous.measurable
    have he : Measurable (eG : G → Gₐ) := eG.continuous.measurable
    have hι' : Measurable (fun t : twistedCentralizer (MonoidHom.id H) γ => ι t.val) :=
      hι.measurable.comp measurable_subtype_coe
    have hIncl : Measurable (fun t : glCentralizer (ι γ) => t.val) := measurable_subtype_coe
    have h := congrArg (Measure.map eG) hμ
    rw [Measure.map_map he hι', Measure.map_map he hIncl] at h
    change (μTH.map σH).map _ = (μTG.map σG).map _
    rw [Measure.map_map hm heH, Measure.map_map hn heG]
    simpa only [Function.comp_def, σH, σG, centralizerEquiv, twistedCentralizerEquiv_apply_coe,
      hEmb] using h
  let P (g : Gₐ) : Prop :=
    ∀ (ηA : Measure (twistedCentralizer (MonoidHom.id M) (eH γ)))
      [ηA.IsHaarMeasure] [ηA.IsMulRightInvariant]
      (ηB : Measure (glCentralizer g)) [ηB.IsHaarMeasure] [ηB.IsMulRightInvariant]
      (ξA : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id M) (eH γ))))
      (ξB : Measure (LeftQuotient (glCentralizer g))),
      IsCompatible _ (μH.map eH) ηA ξA → IsCompatible _ (μG.map eG) ηB ξB →
      ηA.map (fun x : twistedCentralizer (MonoidHom.id M) (eH γ) => B.leviEmbedding A x.val) =
        ηB.map (fun x : glCentralizer g => x.val) →
      Δ γ * orbitalIntegral g ξB φ' = orbitalIntegral (eH γ) ξA f'
  have hP : P (eG (ι γ)) := by
    rw [hEmb]
    have hd : IsRegularSemisimple (B.leviEmbedding A (eH γ)) := hEmb γ ▸ hReg γ hγ
    intro ηA _ _ ηB _ _ ξA ξB hξA hξB hη
    rw [hΔ γ hγ]
    exact hT (eH γ) hd ηA ηB ξA ξB hξA hξB hη φ'
  have hd := hP μA μB νA νB
    (WeightedOrbitalEquiv.isCompatible_map eH γ μH μTH νH hνH)
    (WeightedOrbitalEquiv.isCompatible_map eG (ι γ) μG μTG νG hνG) hmap
  have hG := (integrable_and_twistedOrbitalIntegral_map_equiv eG (MonoidHom.id G)
    (MonoidHom.id Gₐ) (fun _ => rfl) (ι γ) νG φ').2
  have hH := (integrable_and_twistedOrbitalIntegral_map_equiv eH (MonoidHom.id H)
    (MonoidHom.id M) (fun _ => rfl) γ νH f').2
  have hφ : (φ' : Gₐ → ℂ) ∘ eG = φ := by
    funext g
    change φ (eG.symm (eG g)) = φ g
    rw [eG.symm_apply_apply]
  have hw : ω = 1 := MonoidHom.ext hω
  subst ω
  have hOne : ∀ c ∈ glCentralizer (ι γ), (1 : G →* Circle) c = 1 := fun _ _ => rfl
  rw [dite_eq_left hOne, weightedOrbitalIntegral_one]
  rw [show orbitalIntegral (ι γ) νG φ = orbitalIntegral (eG (ι γ)) νB φ' from
    (hφ ▸ hG).symm]
  exact hd.trans hH

end Descent

variable (hm : 0 < m)

local notation "S" => cyclicInductionSplitBlockShape m d hm

variable [MeasurableSpace ((cyclicInductionSplitBlockShape m d hm).Levi A)]
  [BorelSpace ((cyclicInductionSplitBlockShape m d hm).Levi A)]

private def splitLeviTopologicalEquiv (a : F ≃+* A) (ha : Continuous a) (ha' : Continuous a.symm)
    (e : E ≃ₐ[F] (Fin d → F)) (he : Continuous e) (he' : Continuous e.symm) :
    H ≃ₜ* (S).Levi A :=
  let k := generalLinearRingEquiv (n := m) a ha ha'
  let p : (S).Levi F ≃ₜ* (S).Levi A :=
    { toMulEquiv := MulEquiv.piCongrRight fun _ : Fin d => k.toMulEquiv
      continuous_toFun := continuous_pi fun i => k.continuous.comp (continuous_apply i)
      continuous_invFun := continuous_pi fun i => k.symm.continuous.comp (continuous_apply i) }
  (generalLinearEquivPi m e.toRingEquiv he he').trans p

/-- Every continuous compact ambient test admits a continuous compact matching
test on the split inducing group, with the indicated determinant weight. -/
def CyclicInductionSplitArchimedeanMatchingStatement (b : Basis (Fin d) F E)
    (ω : G →* Circle) (Δ : H → ℂ) : Prop :=
  ∀ (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure],
    ∀ φ : C_c(G, ℂ), ∃ f : C_c(H, ℂ),
      AreWeightedTransferMatching (algebraRestrictionEmbedding b m) ω Δ μG μH φ f

set_option maxHeartbeats 1500000 in
/-- Split archimedean matching follows from ordinary descent in standard Levi
coordinates and the split factor identity for a trivial character. -/
theorem cyclicInductionSplitArchimedeanMatching (a : F ≃+* A)
    (ha : Continuous a) (ha' : Continuous a.symm)
    (hDescent : ∀ (μG : Measure Gₐ) [μG.IsHaarMeasure] (μM : Measure ((S).Levi A)) [μM.IsHaarMeasure],
      ArchimedeanParabolicOrbitalDescentStatement S μG μM)
    (e : E ≃ₐ[F] (Fin d → F)) (he : Continuous e) (he' : Continuous e.symm)
    (σ : E ≃ₐ[F] E) (hσ : IsCyclicAlgebra σ d)
    (hshift : ∀ z, e (σ z) = splitCyclicShift F d (e z))
    (b : Basis (Fin d) F E) (e₀ : E) (he₀ : IsUnit e₀)
    (hEig : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
    (aF : F →* ℝ) (haF : ∀ z, aF z = |Algebra.norm ℝ (a z)|)
    (κ : Fˣ →* Circle) (hκ : ∀ z, κ z = 1) (ω : G →* Circle) (hω : ∀ g, ω g = 1) :
    CyclicInductionSplitArchimedeanMatchingStatement (m := m) b ω
      (algebraInductionTransferFactor aF b κ σ e₀) := by
  intro μG _ μH _ φ
  obtain ⟨x, hx⟩ := exists_conj_algebraRestrictionEmbedding_splitLevi hm e b
  let k := generalLinearRingEquiv (n := m * d) a ha ha'
  let eG := (Langlands.Haar.conjugationContinuousMulEquiv x⁻¹).trans k
  let eH := splitLeviTopologicalEquiv hm a ha ha' e he he'
  let ι := algebraRestrictionEmbedding b m
  let : (μG.map eG).IsHaarMeasure := eG.isHaarMeasure_map μG
  let : (μH.map eH).IsHaarMeasure := eH.isHaarMeasure_map μH
  have hEmb (γ : H) : eG (ι γ) = (S).leviEmbedding A (eH γ) := by
    change k (x⁻¹ * ι γ * (x⁻¹)⁻¹) = _
    have hc : x⁻¹ * ι γ * (x⁻¹)⁻¹ = (S).leviEmbedding F (cyclicInductionSplitLeviEquiv hm e γ) := by
      change x⁻¹ * algebraRestrictionEmbedding b m γ * (x⁻¹)⁻¹ = _
      rw [hx γ]
      group
    rw [hc]
    exact Langlands.Jacquet.map_leviEmbedding a.toRingHom S (cyclicInductionSplitLeviEquiv hm e γ)
  have hReg (γ : H) (hγ : IsRegularSemisimple (ι γ)) : IsRegularSemisimple (eG (ι γ)) := by
    change IsRegularSemisimple (k (x⁻¹ * ι γ * (x⁻¹)⁻¹))
    rw [inv_inv]
    exact (generalLinearRingEquiv_isRegularSemisimple_iff a ha ha' _).mpr
      ((isRegularSemisimple_conj_iff x _).mpr hγ)
  have hΔ (γ : H) (hγ : IsRegularSemisimple (ι γ)) :
      algebraInductionTransferFactor aF b κ σ e₀ γ =
        (Real.sqrt |Algebra.norm ℝ (relativeParabolicDiscriminant S A (eH γ))| : ℂ) := by
    have hnonneg z : 0 ≤ aF z := by rw [haF]; exact abs_nonneg _
    rw [algebraInductionTransferFactor_splitLevi_of_trivial hm hσ b e hshift
      e₀ he₀ hEig aF hnonneg κ hκ γ hγ, haF]
    have hDisc : a (relativeParabolicDiscriminant S F (cyclicInductionSplitLeviEquiv hm e γ)) =
        relativeParabolicDiscriminant S A (eH γ) :=
      map_relativeParabolicDiscriminant S a.toRingHom (cyclicInductionSplitLeviEquiv hm e γ)
    rw [hDisc]
  exact splitMatching_of_archimedeanDescent ι ω _ hω eG eH hEmb hReg hΔ μG μH
    (hDescent (μG.map eG) (μH.map eH)) φ

section InfinitePlace

open NumberField NumberField.InfinitePlace Langlands.Global
open scoped Langlands.TraceFormula.PlaceCompletion TensorProduct

variable {K L : Type u} [Field K] [NumberField K] [Field L]
  [Algebra K L] [FiniteDimensional K L] {m d : ℕ} (p : NumberField.InfinitePlace K)

set_option hygiene false in
local notation "Fᵥ" => placeCompletion K (Sum.inl p)
set_option hygiene false in
local notation "Eᵥ" => LocalBaseChangeAlgebra K L (Sum.inl p)
set_option hygiene false in
local notation "Gᵥ" => GeneralLinear (m * d) Fᵥ

variable [MeasurableSpace (GeneralLinear (m * d) Fᵥ)] [BorelSpace (GeneralLinear (m * d) Fᵥ)]
  [MeasurableSpace (GeneralLinear m Eᵥ)] [BorelSpace (GeneralLinear m Eᵥ)]

/-- Matching at an infinite completion for the base-changed basis, local factor,
and given local determinant weight. -/
def CyclicInductionInfinitePlaceMatchingStatement (b : Basis (Fin d) K L)
    (χ : HeckeCharacter K) (hχ : χ.IsUnitary) (σ : L ≃ₐ[K] L) (e₀ : L)
    (ω : Gᵥ →* Circle) : Prop :=
  CyclicInductionSplitArchimedeanMatchingStatement (E := Eᵥ) (m := m) (b.baseChange Fᵥ)
    ω (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inl p))

private local instance archimedeanMatchingGLMeasurable (A : Type*) [NormedField A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _

private local instance archimedeanMatchingGLBorel (A : Type*) [NormedField A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

set_option maxHeartbeats 1700000 in
/-- A split infinite place admits matching tests for the normalized local
transfer factor when the local Hecke component and determinant weight are trivial. -/
theorem cyclicInductionInfinitePlaceMatching (hm : 0 < m)
    (b : Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (hχArch : χ.HasPrescribedInfinityComponent 1) (σ : L ≃ₐ[K] L)
    (hσ : IsCyclicAlgebra σ d) (hs : IsCyclicShiftSplit K L p.Completion σ d)
    (e₀ : L) (he₀ : e₀ ≠ 0) (hEig : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
    (ω : Gᵥ →* Circle) (hω : ∀ g, ω g = 1) :
    CyclicInductionInfinitePlaceMatchingStatement p b χ hχ σ e₀ ω := by
  let hF : IsTopologicalRing Fᵥ := inferInstanceAs (IsTopologicalRing p.Completion)
  let κ := cyclicInductionPlaceCharacter χ hχ (.inl p)
  have hκ (x : Fᵥˣ) : κ x = 1 := by
    apply Circle.ext
    change (χ.infiniteComponent p x : ℂ) = 1
    rw [χ.infiniteComponent_eq_one_of_hasPrescribedInfinityComponent_one hχArch p]
    rfl
  rcases hs with ⟨e, heShift⟩
  let e : Eᵥ ≃ₐ[Fᵥ] (Fin d → Fᵥ) := e
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have he' : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  let σᵥ : Eᵥ ≃ₐ[Fᵥ] Eᵥ := tensorFactorAut Fᵥ σ
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  have hσᵥ : IsCyclicAlgebra σᵥ d := hσ.scalarExtension Fᵥ
  have hshift (z : Eᵥ) : e (σᵥ z) = splitCyclicShift Fᵥ d (e z) := heShift z
  let e₀ᵥ : Eᵥ := Algebra.TensorProduct.includeRight e₀
  have he₀ᵥ : IsUnit e₀ᵥ :=
    (isUnit_iff_ne_zero.mpr he₀).map (Algebra.TensorProduct.includeRight : L →ₐ[K] Eᵥ)
  have hEigᵥ : σᵥ e₀ᵥ = (-1) ^ (m * (d - 1)) * e₀ᵥ := by
    change (Algebra.TensorProduct.includeRight : L →ₐ[K] Eᵥ) (σ e₀) = _
    rw [hEig, map_mul, map_pow, map_neg, map_one]
    rfl
  let aF : p.Completion →* ℝ :=
    { toFun := cyclicInductionPlaceAbs (.inl p)
      map_one' := by
        change ‖(1 : p.Completion)‖ ^ p.mult = 1
        simp
      map_mul' x y := by
        change ‖x * y‖ ^ p.mult = ‖x‖ ^ p.mult * ‖y‖ ^ p.mult
        rw [norm_mul, mul_pow] }
  rcases p.isReal_or_isComplex with hp | hp
  · let a : Fᵥ ≃+* ℝ := Completion.ringEquivRealOfIsReal hp
    let aIso := Completion.isometryEquivRealOfIsReal hp
    refine cyclicInductionSplitArchimedeanMatching (F := Fᵥ) (E := Eᵥ) (A := ℝ)
      (instFTopologicalRing := hF)
      hm a aIso.continuous aIso.symm.continuous
      (fun μG _ μM _ => realArchimedeanParabolicOrbitalDescent _ μG μM)
      e he he' σᵥ hσᵥ hshift (b.baseChange Fᵥ) e₀ᵥ he₀ᵥ hEigᵥ aF ?_ κ hκ ω hω
    intro x
    have hnorm : ‖a x‖ = ‖(show p.Completion from x)‖ :=
      aIso.isometry.norm_map_of_map_zero (map_zero a) x
    change ‖(show p.Completion from x)‖ ^ p.mult = |Algebra.norm ℝ (a x)|
    rw [Algebra.norm_self, MonoidHom.id_apply, ← Real.norm_eq_abs, hnorm,
      NumberField.InfinitePlace.mult, ite_eq_left hp, pow_one]
  · let a : Fᵥ ≃+* ℂ := Completion.ringEquivComplexOfIsComplex hp
    let aIso := Completion.isometryEquivComplexOfIsComplex hp
    refine cyclicInductionSplitArchimedeanMatching (F := Fᵥ) (E := Eᵥ) (A := ℂ)
      (instFTopologicalRing := hF)
      hm a aIso.continuous aIso.symm.continuous
      (fun μG _ μM _ => complexArchimedeanParabolicOrbitalDescent _ μG μM)
      e he he' σᵥ hσᵥ hshift (b.baseChange Fᵥ) e₀ᵥ he₀ᵥ hEigᵥ aF ?_ κ hκ ω hω
    intro x
    have hnorm : ‖a x‖ = ‖(show p.Completion from x)‖ :=
      aIso.isometry.norm_map_of_map_zero (map_zero a) x
    change ‖(show p.Completion from x)‖ ^ p.mult = |Algebra.norm ℝ (a x)|
    rw [Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _),
      Complex.normSq_eq_norm_sq, hnorm, NumberField.InfinitePlace.mult,
      ite_eq_right (not_isReal_iff_isComplex.mpr hp)]

end InfinitePlace

end Langlands.BaseChange
