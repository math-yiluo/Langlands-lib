import Langlands.BaseChange.CyclicInductionArchimedeanMatching
import Langlands.BaseChange.SmoothParabolicConstantTerm

/-! # Smooth nonnegative matching tests at split archimedean places -/

noncomputable section

open MeasureTheory
open scoped CompactlySupported ContDiff Manifold Matrix.Norms.Operator NNReal

namespace Langlands.BaseChange

open Langlands.GeneralLinear Langlands.JacquetLanglands Langlands.QuotientIntegration
  Langlands.TraceFormula WeightedOrbitalEquiv Module

-- The operator norm and the product topology on matrices agree definitionally, but
-- resolving the charts on units needs reduction through the normed-ring instances.
set_option backward.isDefEq.respectTransparency false

universe u v w

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section RegularDescent

variable {A : Type w} [RCLike A] {n : ℕ} (B : BlockShape n)
  [MeasurableSpace (GeneralLinear n A)] [BorelSpace (GeneralLinear n A)]
  [MeasurableSpace (B.Levi A)] [BorelSpace (B.Levi A)]

set_option hygiene false in
local notation "M" => B.Levi A
set_option hygiene false in
local notation "U" => B.unipotentRadical A
set_option hygiene false in
local notation "A[" d "]" => twistedCentralizer (MonoidHom.id M) d
set_option hygiene false in
local notation "H[" d "]" => glCentralizer (B.leviEmbedding A d)

/-- Ordinary parabolic descent over `ℝ` or `ℂ` by a map that sends smooth tests
to tests that are smooth on the invertible block tuples, nonnegative tests to
nonnegative tests, and keeps positivity at Levi points of nonnegative tests. -/
def ArchimedeanRegularParabolicDescentStatement (μG : Measure (GeneralLinear n A))
    (μM : Measure M) : Prop :=
  ∃ T : C_c(GeneralLinear n A, ℂ) → C_c(M, ℂ),
    (∀ (d : M), IsRegularSemisimple (B.leviEmbedding A d) →
      ∀ (μA : Measure A[d]) [μA.IsHaarMeasure] [μA.IsMulRightInvariant]
        (μH : Measure H[d]) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
        (νA : Measure (LeftQuotient A[d])) (νH : Measure (LeftQuotient H[d])),
      IsCompatible A[d] μM μA νA → IsCompatible H[d] μG μH νH →
      μA.map (fun x : A[d] => B.leviEmbedding A x.val) =
        μH.map (fun x : H[d] => x.val) →
      ∀ (f : C_c(GeneralLinear n A, ℂ)),
        (Real.sqrt |Algebra.norm ℝ (relativeParabolicDiscriminant B A d)| : ℂ) *
            orbitalIntegral (B.leviEmbedding A d) νH f =
          orbitalIntegral d νA (T f)) ∧
    (∀ f : C_c(GeneralLinear n A, ℂ), ContMDiff (Archimedean.matrixModel A n) 𝓘(ℝ, ℂ) ∞ f →
      ContDiffOn ℝ ∞ (leviExtension B (T f)) (leviUnitTuples B)) ∧
    ∀ f : C_c(GeneralLinear n A, ℂ), (∀ g, 0 ≤ (f g).re ∧ (f g).im = 0) →
      (∀ x, 0 ≤ (T f x).re ∧ (T f x).im = 0) ∧
      ∀ x, 0 < (f (B.leviEmbedding A x)).re → 0 < (T f x).re

/-- The half modulus as a continuous complex weight. -/
private def halfModulusWeight : C(M, ℂ) :=
  ⟨fun x => (archimedeanLeviHalfModulus B x : ℂ),
    Complex.continuous_ofReal.comp (continuous_archimedeanLeviHalfModulus B)⟩

/-- The explicit descended test is a positive multiple of the weighted constant
term, so it inherits the regularity of the constant term. -/
theorem archimedeanRegularParabolicDescent_of_constantTerm
    (K : Subgroup (GeneralLinear n A)) [CompactSpace K]
    [MeasurableSpace U] [BorelSpace (U × K)] (μX : Measure (U × K))
    [IsFiniteMeasureOnCompacts μX] [μX.IsOpenPosMeasure]
    (μG : Measure (GeneralLinear n A)) (μM : Measure M)
    (h : ArchimedeanParabolicConstantTermDescentStatement B μG μM K μX) :
    ArchimedeanRegularParabolicDescentStatement B μG μM := by
  obtain ⟨c, hc, T, hT, hTf⟩ := h
  let wt := halfModulusWeight (A := A) B
  have hTeq (f : C_c(GeneralLinear n A, ℂ)) (x : M) :
      T f x = ((c : ℝ) : ℂ) * continuousParabolicConstantTerm B K μX wt f x := by
    rw [hTf, continuousParabolicConstantTerm_apply]
    rfl
  have hwt_nonneg (x : M) : 0 ≤ (wt x).re ∧ (wt x).im = 0 :=
    ⟨by simpa [wt, halfModulusWeight] using (archimedeanLeviHalfModulus_pos B x).le,
      by simp [wt, halfModulusWeight]⟩
  have hwt_pos (x : M) : 0 < (wt x).re := by
    simpa [wt, halfModulusWeight] using archimedeanLeviHalfModulus_pos B x
  refine ⟨T, hT, ?_, ?_⟩
  · intro f hf
    have hext : leviExtension B (T f) =
        fun X => ((c : ℝ) : ℂ) * leviExtension B (continuousParabolicConstantTerm B K μX wt f) X := by
      funext X
      unfold leviExtension
      split_ifs
      · exact hTeq f _
      · simp
    rw [hext]
    exact contDiffOn_const.mul (contDiffOn_leviExtension_continuousParabolicConstantTerm B K μX wt
      (contDiffOn_leviExtension_halfModulus B) f hf)
  · intro f hf
    refine ⟨fun x => ?_, fun x hx => ?_⟩
    · obtain ⟨h1, h2⟩ := continuousParabolicConstantTerm_nonneg B K μX wt hwt_nonneg f hf x
      rw [hTeq, Complex.re_ofReal_mul, Complex.im_ofReal_mul, h2, mul_zero]
      exact ⟨mul_nonneg c.2 h1, rfl⟩
    · have h := continuousParabolicConstantTerm_re_pos B K μX wt f hf x (hwt_pos x)
        (hwt_nonneg x).2 hx
      rw [hTeq, Complex.re_ofReal_mul]
      exact mul_pos (by exact_mod_cast hc) h

end RegularDescent

section RealComplex

open Langlands.Archimedean (unitaryCompact)

private local instance smoothMatchingGLMeasurable (E : Type*) [NormedField E] (k : ℕ) :
    MeasurableSpace (GeneralLinear k E) := borel _

private local instance smoothMatchingGLBorel (E : Type*) [NormedField E] (k : ℕ) :
    BorelSpace (GeneralLinear k E) := ⟨rfl⟩

private local instance smoothMatchingGLSecondCountable (E : Type*) [RCLike E] (k : ℕ) :
    SecondCountableTopology (GeneralLinear k E) :=
  (Units.isOpenEmbedding_val (R := Matrix (Fin k) (Fin k) E)).isEmbedding.secondCountableTopology

variable {n : ℕ} (B : BlockShape n)

/-- Ordinary parabolic descent over `ℝ` by a regular map, for any ambient and
Levi Haar measures. -/
theorem realArchimedeanRegularParabolicDescent
    (μG : Measure (GeneralLinear n ℝ)) [μG.IsHaarMeasure]
    (μM : Measure (B.Levi ℝ)) [μM.IsHaarMeasure] :
    ArchimedeanRegularParabolicDescentStatement B μG μM := by
  let : LocallyCompactSpace (B.unipotentRadical ℝ) := B.unipotentRadicalLocallyCompactSpace ℝ
  let : SecondCountableTopology (B.parabolic ℝ) :=
    TopologicalSpace.Subtype.secondCountableTopology (B.parabolic ℝ : Set (GeneralLinear n ℝ))
  let : SecondCountableTopology (B.unipotentRadical ℝ) :=
    TopologicalSpace.Subtype.secondCountableTopology
      (B.unipotentRadical ℝ : Set (B.parabolic ℝ))
  let : SecondCountableTopology (unitaryCompact ℝ n) :=
    TopologicalSpace.Subtype.secondCountableTopology
      (unitaryCompact ℝ n : Set (GeneralLinear n ℝ))
  let ν : Measure (B.unipotentRadical ℝ) := Measure.haar
  let κ : Measure (unitaryCompact ℝ n) := Measure.haar
  let : ν.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  let : κ.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  exact archimedeanRegularParabolicDescent_of_constantTerm B (unitaryCompact ℝ n) (ν.prod κ) μG μM
    (realArchimedeanParabolicConstantTermDescent B μG μM ν κ)

/-- Ordinary parabolic descent over `ℂ` by a regular map, for any ambient and
Levi Haar measures. -/
theorem complexArchimedeanRegularParabolicDescent
    (μG : Measure (GeneralLinear n ℂ)) [μG.IsHaarMeasure]
    (μM : Measure (B.Levi ℂ)) [μM.IsHaarMeasure] :
    ArchimedeanRegularParabolicDescentStatement B μG μM := by
  let : LocallyCompactSpace (B.unipotentRadical ℂ) := B.unipotentRadicalLocallyCompactSpace ℂ
  let : SecondCountableTopology (B.parabolic ℂ) :=
    TopologicalSpace.Subtype.secondCountableTopology (B.parabolic ℂ : Set (GeneralLinear n ℂ))
  let : SecondCountableTopology (B.unipotentRadical ℂ) :=
    TopologicalSpace.Subtype.secondCountableTopology
      (B.unipotentRadical ℂ : Set (B.parabolic ℂ))
  let : SecondCountableTopology (unitaryCompact ℂ n) :=
    TopologicalSpace.Subtype.secondCountableTopology
      (unitaryCompact ℂ n : Set (GeneralLinear n ℂ))
  let ν : Measure (B.unipotentRadical ℂ) := Measure.haar
  let κ : Measure (unitaryCompact ℂ n) := Measure.haar
  let : ν.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  let : κ.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  exact archimedeanRegularParabolicDescent_of_constantTerm B (unitaryCompact ℂ n) (ν.prod κ) μG μM
    (complexArchimedeanParabolicConstantTermDescent B μG μM ν κ)

end RealComplex

section Split

variable {F : Type u} [Field F] [TopologicalSpace F] [instFTopologicalRing : IsTopologicalRing F]
  {E : Type v} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  {A : Type w} [RCLike A] {m d : ℕ}

set_option hygiene false in
local notation "G" => GeneralLinear (m * d) F
set_option hygiene false in
local notation "H" => GeneralLinear m E
set_option hygiene false in
local notation "Gₐ" => GeneralLinear (m * d) A

variable [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
  [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
  [MeasurableSpace (GeneralLinear (m * d) A)] [BorelSpace (GeneralLinear (m * d) A)]

section Descent

variable {B : BlockShape (m * d)} [MeasurableSpace (B.Levi A)] [BorelSpace (B.Levi A)]

omit [Algebra F E] in
set_option maxHeartbeats 1300000 in
/-- A map with the ordinary descent identity, transported to `G` and `H`,
gives the matching test `T (φ ∘ eG⁻¹) ∘ eH`. -/
private theorem splitMatching_of_descentMap
    (ι : H →* G) (ϖ : G →* Circle) (Δ : H → ℂ) (hϖ : ∀ g, ϖ g = 1)
    (eG : G ≃ₜ* Gₐ) (eH : H ≃ₜ* B.Levi A)
    (hEmb : ∀ γ, eG (ι γ) = B.leviEmbedding A (eH γ))
    (hReg : ∀ γ, IsRegularSemisimple (ι γ) → IsRegularSemisimple (eG (ι γ)))
    (hΔ : ∀ γ, IsRegularSemisimple (ι γ) → Δ γ =
      (Real.sqrt |Algebra.norm ℝ (relativeParabolicDiscriminant B A (eH γ))| : ℂ))
    (μG : Measure G) (μH : Measure H) (T : C_c(Gₐ, ℂ) → C_c(B.Levi A, ℂ))
    (hT : ∀ (δ : B.Levi A), IsRegularSemisimple (B.leviEmbedding A δ) →
      ∀ (μA : Measure (twistedCentralizer (MonoidHom.id (B.Levi A)) δ))
        [μA.IsHaarMeasure] [μA.IsMulRightInvariant]
        (μH' : Measure (glCentralizer (B.leviEmbedding A δ)))
        [μH'.IsHaarMeasure] [μH'.IsMulRightInvariant]
        (νA : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (B.Levi A)) δ)))
        (νH : Measure (LeftQuotient (glCentralizer (B.leviEmbedding A δ)))),
      IsCompatible _ (μH.map eH) μA νA → IsCompatible _ (μG.map eG) μH' νH →
      μA.map (fun x : twistedCentralizer (MonoidHom.id (B.Levi A)) δ =>
          B.leviEmbedding A x.val) =
        μH'.map (fun x : glCentralizer (B.leviEmbedding A δ) => x.val) →
      ∀ (f : C_c(Gₐ, ℂ)),
        (Real.sqrt |Algebra.norm ℝ (relativeParabolicDiscriminant B A δ)| : ℂ) *
            orbitalIntegral (B.leviEmbedding A δ) νH f =
          orbitalIntegral δ νA (T f))
    (φ : C_c(G, ℂ)) :
    AreWeightedTransferMatching ι ϖ Δ μG μH φ
      ((T (φ.comp eG.symm.toHomeomorph.toCocompactMap)).comp eH.toHomeomorph.toCocompactMap) := by
  let φ' := φ.comp eG.symm.toHomeomorph.toCocompactMap
  let f' := T φ'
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
  have hw : ϖ = 1 := MonoidHom.ext hϖ
  subst ϖ
  have hOne : ∀ c ∈ glCentralizer (ι γ), (1 : G →* Circle) c = 1 := fun _ _ => rfl
  rw [dite_eq_left hOne, weightedOrbitalIntegral_one]
  rw [show orbitalIntegral (ι γ) νG φ = orbitalIntegral (eG (ι γ)) νB φ' from
    (hφ ▸ hG).symm]
  exact hd.trans hH

end Descent

variable (hm : 0 < m)

set_option hygiene false in
local notation "S" => cyclicInductionSplitBlockShape m d hm

variable [MeasurableSpace ((cyclicInductionSplitBlockShape m d hm).Levi A)]
  [BorelSpace ((cyclicInductionSplitBlockShape m d hm).Levi A)]

/-- The identification of `GL_m(E)` with the split Levi `GL_m(A)^d` given by an
`F`-algebra splitting `E ≅ F^d` and a ring isomorphism `F ≅ A`. -/
def cyclicInductionArchimedeanLeviEquiv (a : F ≃+* A) (ha : Continuous a)
    (ha' : Continuous a.symm) (e : E ≃ₐ[F] (Fin d → F)) (he : Continuous e)
    (he' : Continuous e.symm) : H ≃ₜ* (S).Levi A :=
  let k := generalLinearRingEquiv (n := m) a ha ha'
  let p : (S).Levi F ≃ₜ* (S).Levi A :=
    { toMulEquiv := MulEquiv.piCongrRight fun _ : Fin d => k.toMulEquiv
      continuous_toFun := continuous_pi fun i => k.continuous.comp (continuous_apply i)
      continuous_invFun := continuous_pi fun i => k.symm.continuous.comp (continuous_apply i) }
  (generalLinearEquivPi m e.toRingEquiv he he').trans p

/-- Every continuous compact ambient test `φ` has a continuous compact matching
test `f` on the split inducing group, for the indicated determinant weight, such
that: if `φ` is smooth in the coordinates given by `a`, then `f` is smooth on the
invertible block tuples in the coordinates of `cyclicInductionArchimedeanLeviEquiv`;
if `φ` is nonnegative, then `f` is nonnegative and `f h` has positive real part
whenever `φ (ι h)` does. -/
def CyclicInductionSmoothSplitArchimedeanMatchingStatement (a : F ≃+* A) (ha : Continuous a)
    (ha' : Continuous a.symm) (e : E ≃ₐ[F] (Fin d → F)) (he : Continuous e)
    (he' : Continuous e.symm) (b : Basis (Fin d) F E) (ϖ : G →* Circle) (Δ : H → ℂ) : Prop :=
  ∀ (μG : Measure G) [μG.IsHaarMeasure] (μH : Measure H) [μH.IsHaarMeasure] (φ : C_c(G, ℂ)),
    ∃ f : C_c(H, ℂ), AreWeightedTransferMatching (algebraRestrictionEmbedding b m) ϖ Δ μG μH φ f ∧
      (ContMDiff (Archimedean.matrixModel A (m * d)) 𝓘(ℝ, ℂ) ∞
          (fun g => φ ((generalLinearRingEquiv (n := m * d) a ha ha').symm g)) →
        ContDiffOn ℝ ∞ (leviExtension (S)
          (fun t => f ((cyclicInductionArchimedeanLeviEquiv hm a ha ha' e he he').symm t)))
          (leviUnitTuples (S))) ∧
      ((∀ g, 0 ≤ (φ g).re ∧ (φ g).im = 0) →
        (∀ h, 0 ≤ (f h).re ∧ (f h).im = 0) ∧
        ∀ h, 0 < (φ (algebraRestrictionEmbedding b m h)).re → 0 < (f h).re)

set_option maxHeartbeats 1500000 in
/-- Split archimedean matching by the regular ordinary descent in standard Levi
coordinates and the split factor identity for a trivial character. -/
theorem cyclicInductionSmoothSplitArchimedeanMatching (a : F ≃+* A)
    (ha : Continuous a) (ha' : Continuous a.symm)
    (hDescent : ∀ (μG : Measure Gₐ) [μG.IsHaarMeasure] (μM : Measure ((S).Levi A))
      [μM.IsHaarMeasure], ArchimedeanRegularParabolicDescentStatement (S) μG μM)
    (e : E ≃ₐ[F] (Fin d → F)) (he : Continuous e) (he' : Continuous e.symm)
    (σ : E ≃ₐ[F] E) (hσ : IsCyclicAlgebra σ d)
    (hshift : ∀ z, e (σ z) = splitCyclicShift F d (e z))
    (b : Basis (Fin d) F E) (e₀ : E) (he₀ : IsUnit e₀)
    (hEig : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
    (aF : F →* ℝ) (haF : ∀ z, aF z = |Algebra.norm ℝ (a z)|)
    (κ : Fˣ →* Circle) (hκ : ∀ z, κ z = 1) (ϖ : G →* Circle) (hϖ : ∀ g, ϖ g = 1) :
    CyclicInductionSmoothSplitArchimedeanMatchingStatement hm a ha ha' e he he' b ϖ
      (algebraInductionTransferFactor aF b κ σ e₀) := by
  intro μG _ μH _ φ
  obtain ⟨x, hx⟩ := exists_conj_algebraRestrictionEmbedding_splitLevi hm e b
  let k := generalLinearRingEquiv (n := m * d) a ha ha'
  let eG := (Langlands.Haar.conjugationContinuousMulEquiv x⁻¹).trans k
  let eH := cyclicInductionArchimedeanLeviEquiv hm a ha ha' e he he'
  let ι := algebraRestrictionEmbedding b m
  let : (μG.map eG).IsHaarMeasure := eG.isHaarMeasure_map μG
  let : (μH.map eH).IsHaarMeasure := eH.isHaarMeasure_map μH
  have hEmb (γ : H) : eG (ι γ) = (S).leviEmbedding A (eH γ) := by
    change k (x⁻¹ * ι γ * (x⁻¹)⁻¹) = _
    have hc : x⁻¹ * ι γ * (x⁻¹)⁻¹ =
        (S).leviEmbedding F (cyclicInductionSplitLeviEquiv hm e γ) := by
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
  obtain ⟨T, hT, hTsmooth, hTpos⟩ := hDescent (μG.map eG) (μH.map eH)
  let φ' := φ.comp eG.symm.toHomeomorph.toCocompactMap
  refine ⟨(T φ').comp eH.toHomeomorph.toCocompactMap,
    splitMatching_of_descentMap ι ϖ _ hϖ eG eH hEmb hReg hΔ μG μH T hT φ, ?_, ?_⟩
  · intro hsm
    have hpt (g : Gₐ) : φ' g = φ (k.symm (k x * g * k x⁻¹)) := by
      change φ (eG.symm g) = _
      congr 1
      rw [eG.symm_apply_eq]
      change g = k (x⁻¹ * k.symm (k x * g * k x⁻¹) * x⁻¹⁻¹)
      rw [map_mul k.symm, map_mul k.symm, k.symm_apply_apply, k.symm_apply_apply, inv_inv]
      rw [show x⁻¹ * (x * k.symm g * x⁻¹) * x = k.symm g by group, k.apply_symm_apply]
    have hconj : ContMDiff (Archimedean.matrixModel A (m * d)) (Archimedean.matrixModel A (m * d))
        ∞ (fun g : Gₐ => k x * g * k x⁻¹) :=
      (contMDiff_const.mul contMDiff_id).mul contMDiff_const
    have hφ' : ContMDiff (Archimedean.matrixModel A (m * d)) 𝓘(ℝ, ℂ) ∞ φ' := by
      rw [show (φ' : Gₐ → ℂ) = (fun g => φ (k.symm g)) ∘ (fun g : Gₐ => k x * g * k x⁻¹) from
        funext hpt]
      exact hsm.comp hconj
    have hf : (fun t => ((T φ').comp eH.toHomeomorph.toCocompactMap) (eH.symm t)) =
        (T φ' : (S).Levi A → ℂ) := by
      funext t
      change T φ' (eH (eH.symm t)) = _
      rw [eH.apply_symm_apply]
    rw [hf]
    exact hTsmooth φ' hφ'
  · intro hnn
    obtain ⟨h1, h2⟩ := hTpos φ' fun g => hnn _
    refine ⟨fun h => h1 (eH h), fun h hpos => h2 (eH h) ?_⟩
    change 0 < (φ (eG.symm ((S).leviEmbedding A (eH h)))).re
    rw [← hEmb, eG.symm_apply_apply]
    exact hpos

end Split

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

private local instance smoothPlaceGLMeasurable (A : Type*) [NormedField A] (n : ℕ) :
    MeasurableSpace (GeneralLinear n A) := borel _

private local instance smoothPlaceGLBorel (A : Type*) [NormedField A] (n : ℕ) :
    BorelSpace (GeneralLinear n A) := ⟨rfl⟩

variable [MeasurableSpace (GeneralLinear (m * d) Fᵥ)] [BorelSpace (GeneralLinear (m * d) Fᵥ)]
  [MeasurableSpace (GeneralLinear m Eᵥ)] [BorelSpace (GeneralLinear m Eᵥ)]

set_option maxHeartbeats 1700000 in
/-- Smooth nonnegative matching at an infinite place for any ring isomorphism of
the completion with `ℝ` or `ℂ` under which the place absolute value is the
absolute value of the norm. -/
private theorem infinitePlaceSmoothMatching_of_ringEquiv {A : Type} [RCLike A] (hm : 0 < m)
    (a : Fᵥ ≃+* A) (ha : Continuous a) (ha' : Continuous a.symm)
    (hDescent : ∀ (μG : Measure (GeneralLinear (m * d) A)) [μG.IsHaarMeasure]
      (μM : Measure ((cyclicInductionSplitBlockShape m d hm).Levi A)) [μM.IsHaarMeasure],
      ArchimedeanRegularParabolicDescentStatement (cyclicInductionSplitBlockShape m d hm) μG μM)
    (haF : ∀ x : Fᵥ, cyclicInductionPlaceAbs (.inl p) x = |Algebra.norm ℝ (a x)|)
    (b : Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (hχArch : χ.HasPrescribedInfinityComponent 1) (σ : L ≃ₐ[K] L)
    (hσ : IsCyclicAlgebra σ d) (e : Eᵥ ≃ₐ[Fᵥ] (Fin d → Fᵥ))
    (heShift : ∀ z, e (tensorFactorAut Fᵥ σ z) = splitCyclicShift Fᵥ d (e z))
    (e₀ : L) (he₀ : e₀ ≠ 0) (hEig : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
    (ϖ : Gᵥ →* Circle) (hϖ : ∀ g, ϖ g = 1) :
    CyclicInductionSmoothSplitArchimedeanMatchingStatement (E := Eᵥ) hm a ha ha' e
      (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
      (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap) (b.baseChange Fᵥ) ϖ
      (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inl p)) := by
  let hF : IsTopologicalRing Fᵥ := inferInstanceAs (IsTopologicalRing p.Completion)
  let κ := cyclicInductionPlaceCharacter χ hχ (.inl p)
  have hκ (x : Fᵥˣ) : κ x = 1 := by
    apply Circle.ext
    change (χ.infiniteComponent p x : ℂ) = 1
    rw [χ.infiniteComponent_eq_one_of_hasPrescribedInfinityComponent_one hχArch p]
    rfl
  let σᵥ : Eᵥ ≃ₐ[Fᵥ] Eᵥ := tensorFactorAut Fᵥ σ
  let : Algebra.FormallyUnramified K L := Algebra.FormallyUnramified.of_isSeparable K L
  have hσᵥ : IsCyclicAlgebra σᵥ d := hσ.scalarExtension Fᵥ
  let e₀ᵥ : Eᵥ := Algebra.TensorProduct.includeRight e₀
  have he₀ᵥ : IsUnit e₀ᵥ :=
    (isUnit_iff_ne_zero.mpr he₀).map (Algebra.TensorProduct.includeRight : L →ₐ[K] Eᵥ)
  have hEigᵥ : σᵥ e₀ᵥ = (-1) ^ (m * (d - 1)) * e₀ᵥ := by
    change (Algebra.TensorProduct.includeRight : L →ₐ[K] Eᵥ) (σ e₀) = _
    rw [hEig, map_mul, map_pow, map_neg, map_one]
  let aF : p.Completion →* ℝ :=
    { toFun := cyclicInductionPlaceAbs (.inl p)
      map_one' := by
        change ‖(1 : p.Completion)‖ ^ p.mult = 1
        simp
      map_mul' x y := by
        change ‖x * y‖ ^ p.mult = ‖x‖ ^ p.mult * ‖y‖ ^ p.mult
        rw [norm_mul, mul_pow] }
  exact cyclicInductionSmoothSplitArchimedeanMatching (F := Fᵥ) (E := Eᵥ) (A := A)
    (instFTopologicalRing := hF) hm a ha ha' hDescent e
    (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
    (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap) σᵥ hσᵥ heShift
    (b.baseChange Fᵥ) e₀ᵥ he₀ᵥ hEigᵥ aF haF κ hκ ϖ hϖ

set_option maxHeartbeats 1700000 in
/-- At a real place where the cyclic algebra splits with the cyclic shift, smooth
nonnegative matching tests exist for the normalized local transfer factor when the
local Hecke component and the determinant weight are trivial. Smoothness on the
ambient group is read through the identification of the completion with `ℝ`. -/
theorem cyclicInductionRealPlaceSmoothMatching (hm : 0 < m) (hp : p.IsReal)
    (b : Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (hχArch : χ.HasPrescribedInfinityComponent 1) (σ : L ≃ₐ[K] L)
    (hσ : IsCyclicAlgebra σ d) (e : Eᵥ ≃ₐ[Fᵥ] (Fin d → Fᵥ))
    (heShift : ∀ z, e (tensorFactorAut Fᵥ σ z) = splitCyclicShift Fᵥ d (e z))
    (e₀ : L) (he₀ : e₀ ≠ 0) (hEig : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
    (ϖ : Gᵥ →* Circle) (hϖ : ∀ g, ϖ g = 1) :
    CyclicInductionSmoothSplitArchimedeanMatchingStatement (F := Fᵥ) (E := Eᵥ) hm
      (show Fᵥ ≃+* ℝ from Completion.ringEquivRealOfIsReal hp) (Completion.isometryEquivRealOfIsReal hp).continuous
      (Completion.isometryEquivRealOfIsReal hp).symm.continuous e
      (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
      (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap) (b.baseChange Fᵥ) ϖ
      (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inl p)) := by
  let a : Fᵥ ≃+* ℝ := Completion.ringEquivRealOfIsReal hp
  let aIso := Completion.isometryEquivRealOfIsReal hp
  refine infinitePlaceSmoothMatching_of_ringEquiv p hm a aIso.continuous aIso.symm.continuous
    (fun μG _ μM _ => realArchimedeanRegularParabolicDescent _ μG μM) ?_ b χ hχ hχArch σ hσ e
    heShift e₀ he₀ hEig ϖ hϖ
  intro x
  have hnorm : ‖a x‖ = ‖(show p.Completion from x)‖ :=
    aIso.isometry.norm_map_of_map_zero (map_zero a) x
  change ‖(show p.Completion from x)‖ ^ p.mult = |Algebra.norm ℝ (a x)|
  rw [Algebra.norm_self, MonoidHom.id_apply, ← Real.norm_eq_abs, hnorm,
    NumberField.InfinitePlace.mult, ite_eq_left hp, pow_one]

set_option maxHeartbeats 1700000 in
/-- At a complex place where the cyclic algebra splits with the cyclic shift,
smooth nonnegative matching tests exist for the normalized local transfer factor
when the local Hecke component and the determinant weight are trivial. Smoothness
on the ambient group is read through the identification of the completion with
`ℂ`. -/
theorem cyclicInductionComplexPlaceSmoothMatching (hm : 0 < m) (hp : p.IsComplex)
    (b : Basis (Fin d) K L) (χ : HeckeCharacter K) (hχ : χ.IsUnitary)
    (hχArch : χ.HasPrescribedInfinityComponent 1) (σ : L ≃ₐ[K] L)
    (hσ : IsCyclicAlgebra σ d) (e : Eᵥ ≃ₐ[Fᵥ] (Fin d → Fᵥ))
    (heShift : ∀ z, e (tensorFactorAut Fᵥ σ z) = splitCyclicShift Fᵥ d (e z))
    (e₀ : L) (he₀ : e₀ ≠ 0) (hEig : σ e₀ = (-1) ^ (m * (d - 1)) * e₀)
    (ϖ : Gᵥ →* Circle) (hϖ : ∀ g, ϖ g = 1) :
    CyclicInductionSmoothSplitArchimedeanMatchingStatement (F := Fᵥ) (E := Eᵥ) hm
      (show Fᵥ ≃+* ℂ from Completion.ringEquivComplexOfIsComplex hp)
      (Completion.isometryEquivComplexOfIsComplex hp).continuous
      (Completion.isometryEquivComplexOfIsComplex hp).symm.continuous e
      (IsModuleTopology.continuous_of_linearMap e.toLinearMap)
      (IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap) (b.baseChange Fᵥ) ϖ
      (cyclicInductionPlaceFactor b χ hχ σ e₀ (.inl p)) := by
  let a : Fᵥ ≃+* ℂ := Completion.ringEquivComplexOfIsComplex hp
  let aIso := Completion.isometryEquivComplexOfIsComplex hp
  refine infinitePlaceSmoothMatching_of_ringEquiv p hm a aIso.continuous aIso.symm.continuous
    (fun μG _ μM _ => complexArchimedeanRegularParabolicDescent _ μG μM) ?_ b χ hχ hχArch σ hσ e
    heShift e₀ he₀ hEig ϖ hϖ
  intro x
  have hnorm : ‖a x‖ = ‖(show p.Completion from x)‖ :=
    aIso.isometry.norm_map_of_map_zero (map_zero a) x
  change ‖(show p.Completion from x)‖ ^ p.mult = |Algebra.norm ℝ (a x)|
  rw [Algebra.norm_complex_apply, abs_of_nonneg (Complex.normSq_nonneg _),
    Complex.normSq_eq_norm_sq, hnorm, NumberField.InfinitePlace.mult,
    ite_eq_right (not_isReal_iff_isComplex.mpr hp)]

end InfinitePlace

end Langlands.BaseChange
