import Langlands.Analysis.Local.QuotientProductPushforward
import Langlands.Analysis.Local.WeightedOrbitalSubgroupDescent
import Langlands.BaseChange.ArchimedeanRadicalDiscriminant
import Langlands.BaseChange.GeneralLinearLeviDiscriminant
import Langlands.BaseChange.RelativeParabolicDiscriminantRegular
import Langlands.Global.RankinSelberg.ComplexParabolicHaar
import Langlands.Global.RankinSelberg.RealParabolicHaar

/-! # Normalized ordinary orbital descent at archimedean places -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped CompactlySupported ENNReal NNReal

namespace Langlands.BaseChange

open Langlands.GeneralLinear Langlands.JacquetLanglands Langlands.QuotientIntegration
  Langlands.TraceFormula

universe u

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {F : Type u} [NormedField F] [NormedAlgebra ℝ F] {n : ℕ} (B : BlockShape n)

local notation "G" => GeneralLinear n F
local notation "M" => B.Levi F
local notation "U" => B.unipotentRadical F
local notation "A[" d "]" => twistedCentralizer (MonoidHom.id M) d
local notation "H[" d "]" => glCentralizer (B.leviEmbedding F d)

private def radicalInclusion (u : U) : G := u.val.val

section Haar

variable [FiniteDimensional ℝ F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]
  [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]

private theorem map_parabolicRadicalDisplacement_haar [LocallyCompactSpace U]
    [SecondCountableTopology U] (ν : Measure U) [ν.IsHaarMeasure] (m : M)
    (hD : relativeParabolicDiscriminant B F m ≠ 0) :
    ν.map (parabolicRadicalDisplacement B m) =
      ENNReal.ofReal ((Real.sqrt |Algebra.norm ℝ (relativeParabolicDiscriminant B F m)|)⁻¹ *
        archimedeanLeviHalfModulus B m) • ν := by
  let V (ij : B.UpperPair) := Matrix (Fin (B.size ij.1.1)) (Fin (B.size ij.1.2)) F
  let : ∀ ij : B.UpperPair, LocallyCompactSpace (V ij) := fun ij => inferInstanceAs
    (LocallyCompactSpace (Fin (B.size ij.1.1) → Fin (B.size ij.1.2) → F))
  let : ∀ ij : B.UpperPair, SecondCountableTopology (V ij) := fun ij => inferInstanceAs
    (SecondCountableTopology (Fin (B.size ij.1.1) → Fin (B.size ij.1.2) → F))
  let μ : ∀ ij, Measure (V ij) := fun _ => Measure.addHaar
  let : ∀ ij, (μ ij).IsAddHaarMeasure := fun _ => inferInstance
  let : ∀ ij, SigmaFinite (μ ij) := fun ij => by infer_instance
  let ν₀ := (Measure.pi μ).map (B.radicalCoordinates F).symm
  let : ν₀.IsHaarMeasure :=
    B.coordinateHaar_of_triangular F HarmonicAnalysis.finiteTriangularTranslation μ
  have hν := isMulLeftInvariant_eq_smul ν ν₀
  have hmap := map_parabolicRadicalDisplacement_archimedean B m μ
    (fun ij => inferInstance) hD
  rw [hν, Measure.map_smul _ (continuous_parabolicRadicalDisplacement B m).aemeasurable]
  change haarScalarFactor ν ν₀ •
      ((Measure.pi μ).map (B.radicalCoordinates F).symm).map
        (parabolicRadicalDisplacement B m) = _
  rw [hmap, smul_comm]

end Haar

variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace (B.Levi F)] [BorelSpace (B.Levi F)]

/-- Every continuous compact ambient test admits a continuous compact Levi
test with the corresponding ordinary orbital integrals. The normalization is
the square root of the absolute relative discriminant, with the absolute
value given by the norm to the reals. -/
def ArchimedeanParabolicOrbitalDescentStatement [FiniteDimensional ℝ F]
    (μG : Measure G) (μM : Measure M) : Prop :=
  ∃ T : C_c(G, ℂ) → C_c(M, ℂ),
    ∀ (d : M), IsRegularSemisimple (B.leviEmbedding F d) →
    ∀ (μA : Measure A[d]) [μA.IsHaarMeasure] [μA.IsMulRightInvariant]
      (μH : Measure H[d]) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
      (νA : Measure (LeftQuotient A[d])) (νH : Measure (LeftQuotient H[d])),
    IsCompatible A[d] μM μA νA → IsCompatible H[d] μG μH νH →
    μA.map (fun x : A[d] => B.leviEmbedding F x.val) =
      μH.map (fun x : H[d] => x.val) →
    ∀ (f : C_c(G, ℂ)),
      (Real.sqrt |Algebra.norm ℝ (relativeParabolicDiscriminant B F d)| : ℂ) *
          orbitalIntegral (B.leviEmbedding F d) νH f =
        orbitalIntegral d νA (T f)

/-- Ordinary parabolic descent through the explicit constant term. There are a
positive constant `c` and a map `T` with the descent identity of
`ArchimedeanParabolicOrbitalDescentStatement`, where `T f` at a Levi element
is `c` times the archimedean half modulus times the integral over `U × K`, for
the measure `μX`, of `f` at the `K`-conjugates of the Levi-radical translates. -/
def ArchimedeanParabolicConstantTermDescentStatement [FiniteDimensional ℝ F]
    (μG : Measure G) (μM : Measure M) (K : Subgroup G)
    [MeasurableSpace (B.unipotentRadical F)] (μX : Measure (U × K)) : Prop :=
  ∃ c : ℝ≥0, 0 < c ∧ ∃ T : C_c(G, ℂ) → C_c(M, ℂ),
    (∀ (d : M), IsRegularSemisimple (B.leviEmbedding F d) →
      ∀ (μA : Measure A[d]) [μA.IsHaarMeasure] [μA.IsMulRightInvariant]
        (μH : Measure H[d]) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
        (νA : Measure (LeftQuotient A[d])) (νH : Measure (LeftQuotient H[d])),
      IsCompatible A[d] μM μA νA → IsCompatible H[d] μG μH νH →
      μA.map (fun x : A[d] => B.leviEmbedding F x.val) =
        μH.map (fun x : H[d] => x.val) →
      ∀ (f : C_c(G, ℂ)),
        (Real.sqrt |Algebra.norm ℝ (relativeParabolicDiscriminant B F d)| : ℂ) *
            orbitalIntegral (B.leviEmbedding F d) νH f =
          orbitalIntegral d νA (T f)) ∧
    ∀ (f : C_c(G, ℂ)) (m : M), T f m = (c : ℂ) * ((archimedeanLeviHalfModulus B m : ℂ) *
      ∫ p : U × K, f ((p.2 : G)⁻¹ * (B.leviEmbedding F m * ((p.1 : B.parabolic F) : G)) *
        (p.2 : G)) ∂μX)

section Product

variable [FiniteDimensional ℝ F] [SecondCountableTopology F]
  [MeasurableSpace F] [BorelSpace F]
  [SecondCountableTopology (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
  [SecondCountableTopology (B.Levi F)] [LocallyCompactSpace (B.Levi F)]
  [MeasurableSpace (B.unipotentRadical F)] [BorelSpace (B.unipotentRadical F)]
  [LocallyCompactSpace (B.unipotentRadical F)]

private def descentWeight : C(M, ℝ≥0) :=
  ⟨fun m => ⟨archimedeanLeviHalfModulus B m, (archimedeanLeviHalfModulus_pos B m).le⟩,
    (continuous_archimedeanLeviHalfModulus B).subtype_mk _⟩

private def descentComplexWeight : C(M, ℂ) :=
  ⟨fun m => (archimedeanLeviHalfModulus B m : ℂ),
    Complex.continuous_ofReal.comp (continuous_archimedeanLeviHalfModulus B)⟩

set_option maxHeartbeats 1200000 in
private theorem archimedeanParabolicConstantTermDescent_of_product
    (K : Subgroup G) [CompactSpace K] (μG : Measure G) [IsFiniteMeasureOnCompacts μG]
    (μM : Measure M) [IsFiniteMeasureOnCompacts μM]
    (ν : Measure U) [ν.IsHaarMeasure] (κ : Measure K) [κ.IsHaarMeasure]
    (c : ℝ≥0) (hc : 0 < c)
    (hG : μG = c • ((μM.prod ν).prod κ).map (fun p : (M × U) × K =>
      B.leviEmbedding F p.1.1 * radicalInclusion B p.1.2 * p.2.val)) :
    ArchimedeanParabolicConstantTermDescentStatement B μG μM K (ν.prod κ) := by
  let : SecondCountableTopology (B.parabolic F) :=
    TopologicalSpace.Subtype.secondCountableTopology (B.parabolic F : Set G)
  let : SecondCountableTopology U :=
    TopologicalSpace.Subtype.secondCountableTopology (B.unipotentRadical F : Set (B.parabolic F))
  let : SecondCountableTopology K :=
    TopologicalSpace.Subtype.secondCountableTopology (K : Set G)
  let : SigmaFinite ν := inferInstance
  let : SigmaFinite κ := inferInstance
  let μX := ν.prod κ
  let : SFinite μX := inferInstanceAs (SFinite (ν.prod κ))
  let t (p : U × K) : G := radicalInclusion B p.1 * p.2.val
  have ht : Continuous t :=
    ((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)
  have hprod : μG = c • (μM.prod μX).map (fun p : M × (U × K) =>
      B.leviEmbedding F p.1 * t p.2) := by
    have hcont : Continuous fun p : M × (U × K) => B.leviEmbedding F p.1 * t p.2 :=
      ((B.leviEmbeddingContinuous F).continuous.comp continuous_fst).mul (ht.comp continuous_snd)
    rw [← Measure.prodAssoc_prod, Measure.map_map hcont.measurable
      MeasurableEquiv.prodAssoc.measurable]
    change μG = c • ((μM.prod ν).prod κ).map (fun p : (M × U) × K =>
      B.leviEmbedding F p.1.1 * (radicalInclusion B p.1.2 * p.2.val))
    simpa only [mul_assoc] using hG
  refine ⟨c, hc, fun f => (c : ℂ) • continuousParabolicConstantTerm B K μX
    (descentComplexWeight B) f, ?_, fun f m => rfl⟩
  intro d hd μA _ _ μH _ _ νA νH hνA hνH hMeasures f
  have hC := glCentralizer_le_leviSubgroup_of_isRegularSemisimple B d hd
  have hA : IsClosed (A[d] : Set M) := isClosed_twistedCentralizer_id d
  have hH : IsClosed (H[d] : Set G) := isClosed_twistedCentralizer_id (B.leviEmbedding F d)
  let e := leviCentralizerEquiv B d hC
  have he (x : A[d]) : (e x).val = B.leviEmbedding F x.val := rfl
  have hmap : μA.map e = μH := by
    apply hH.isClosedEmbedding_subtypeVal.measurableEmbedding.map_injective
    have heMeas : Measurable (e : A[d] → H[d]) := e.continuous.measurable
    calc
      ((μA.map e).map Subtype.val) = μA.map (fun x : A[d] => (e x).val) :=
        Measure.map_map continuous_subtype_val.measurable heMeas
      _ = μH.map Subtype.val := hMeasures
  have hq : νH = (c : ℝ≥0∞) • (νA.prod μX).map (parabolicOrbitalQuotientMap B K d hC) :=
    quotientMeasure_eq_smul_map_product A[d] H[d] (B.leviEmbeddingContinuous F) t
      hA hH ht e he μM μG μA μH hmap μX νA νH hνA hνH c hprod
  let : νH.Regular := hνH.regular
  let : νA.Regular := hνA.regular
  let : LocallyCompactSpace (LeftQuotient A[d]) := leftQuotient_locallyCompactSpace A[d]
  let : SecondCountableTopology (LeftQuotient A[d]) :=
    (leftQuotient_isOpenQuotientMap A[d]).secondCountableTopology
  let D := Real.sqrt |Algebra.norm ℝ (relativeParabolicDiscriminant B F d)|
  have hD₀ := relativeParabolicDiscriminant_ne_zero B hd
  have hD : 0 < D := Real.sqrt_pos.2 (abs_pos.2 (Algebra.norm_ne_zero_iff.mpr hD₀))
  let scale : ℝ≥0 := ⟨D⁻¹, inv_nonneg.mpr hD.le⟩
  have hpush (a : M) : let m := a⁻¹ * d * a
      μX.map (Prod.map (parabolicRadicalDisplacement B m) id) =
        ((scale * descentWeight B m : ℝ≥0) : ℝ≥0∞) • μX := by
    intro m
    have hdisc : relativeParabolicDiscriminant B F m = relativeParabolicDiscriminant B F d := by
      simpa only [m, inv_inv] using relativeParabolicDiscriminant_conj B F a⁻¹ d
    have hm := map_parabolicRadicalDisplacement_haar B ν m (by simpa only [hdisc] using hD₀)
    rw [hdisc] at hm
    dsimp only [μX]
    rw [← Measure.map_prod_map ν κ (continuous_parabolicRadicalDisplacement B m).measurable
      measurable_id, Measure.map_id, hm, Measure.prod_smul_left]
    congr 1
    exact ENNReal.ofReal_coe_nnreal (p := scale * descentWeight B m)
  have hdescent := orbitalIntegral_eq_continuousParabolicConstantTerm B K μX d hd hC
    νA νH c hc hq (descentWeight B) scale hpush f
  change (D : ℂ) * twistedOrbitalIntegral (MonoidHom.id G) (B.leviEmbedding F d) νH f = _
  rw [hdescent]
  have hscale : (D : ℂ) * (scale : ℂ) = 1 := by
    exact_mod_cast mul_inv_cancel₀ hD.ne'
  let term := continuousParabolicConstantTerm B K μX (descentComplexWeight B) f
  change (D : ℂ) * ((c : ℂ) * (scale : ℂ) * orbitalIntegral d νA term) =
    orbitalIntegral d νA ((c : ℂ) • term)
  have hsmul : orbitalIntegral d νA ((c : ℂ) • term) = (c : ℂ) * orbitalIntegral d νA term := by
    have horbit : twistedOrbitFunction (MonoidHom.id M) d ((c : ℂ) • term : C_c(M, ℂ)) =
        fun q => (c : ℂ) * twistedOrbitFunction (MonoidHom.id M) d term q := by
      funext q
      induction q using Quotient.inductionOn
      rfl
    exact (congrArg (fun g => ∫ q, g q ∂νA) horbit).trans (integral_const_mul _ _)
  rw [hsmul]
  linear_combination ((c : ℂ) * orbitalIntegral d νA term) * hscale

end Product

section RealComplex

open Langlands.Archimedean (unitaryCompact)
open Langlands.Global.RankinSelbergGlobal
open scoped Matrix.Norms.Operator

private local instance archimedeanGLMeasurable (E : Type*) [NormedField E] (k : ℕ) :
    MeasurableSpace (GeneralLinear k E) := borel _

private local instance archimedeanGLBorel (E : Type*) [NormedField E] (k : ℕ) :
    BorelSpace (GeneralLinear k E) := ⟨rfl⟩

private local instance archimedeanGLSecondCountable (E : Type*) [RCLike E]
    [SecondCountableTopology E] (k : ℕ) :
    SecondCountableTopology (GeneralLinear k E) :=
  (Units.isOpenEmbedding_val (R := Matrix (Fin k) (Fin k) E)).isEmbedding.secondCountableTopology

private local instance archimedeanGLLocallyCompact (E : Type*) [RCLike E]
    [LocallyCompactSpace E] (k : ℕ) : LocallyCompactSpace (GeneralLinear k E) :=
  (Units.isOpenEmbedding_val (R := Matrix (Fin k) (Fin k) E)).locallyCompactSpace

/-- Ordinary parabolic descent over `ℝ` for any ambient and Levi Haar measures. -/
theorem realArchimedeanParabolicOrbitalDescent
    (μG : Measure (GeneralLinear n ℝ)) [μG.IsHaarMeasure]
    (μM : Measure (B.Levi ℝ)) [μM.IsHaarMeasure] :
    ArchimedeanParabolicOrbitalDescentStatement B μG μM := by
  let : LocallyCompactSpace (B.unipotentRadical ℝ) := B.unipotentRadicalLocallyCompactSpace ℝ
  let ν : Measure (B.unipotentRadical ℝ) := Measure.haar
  let κ : Measure (unitaryCompact ℝ n) := Measure.haar
  let : ν.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  let : κ.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  obtain ⟨c, hc, hG, _⟩ := RealParabolicHaar.realParabolicHaar n B μG μM ν κ
    inferInstance inferInstance inferInstance inferInstance
  obtain ⟨-, -, T, hT, -⟩ := archimedeanParabolicConstantTermDescent_of_product B
    (unitaryCompact ℝ n) μG μM ν κ c hc hG
  exact ⟨T, hT⟩

/-- Ordinary parabolic descent over `ℂ` for any ambient and Levi Haar measures. -/
theorem complexArchimedeanParabolicOrbitalDescent
    (μG : Measure (GeneralLinear n ℂ)) [μG.IsHaarMeasure]
    (μM : Measure (B.Levi ℂ)) [μM.IsHaarMeasure] :
    ArchimedeanParabolicOrbitalDescentStatement B μG μM := by
  let : LocallyCompactSpace (B.unipotentRadical ℂ) := B.unipotentRadicalLocallyCompactSpace ℂ
  let ν : Measure (B.unipotentRadical ℂ) := Measure.haar
  let κ : Measure (unitaryCompact ℂ n) := Measure.haar
  let : ν.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  let : κ.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  obtain ⟨c, hc, hG, _⟩ := ComplexParabolicHaar.complexParabolicHaar n B μG μM ν κ
    inferInstance inferInstance inferInstance inferInstance
  obtain ⟨-, -, T, hT, -⟩ := archimedeanParabolicConstantTermDescent_of_product B
    (unitaryCompact ℂ n) μG μM ν κ c hc hG
  exact ⟨T, hT⟩

/-- Ordinary parabolic descent over `ℝ` through the explicit constant term, for
any ambient and Levi Haar measures and Haar measures on the radical and on the
orthogonal group. -/
theorem realArchimedeanParabolicConstantTermDescent
    (μG : Measure (GeneralLinear n ℝ)) [μG.IsHaarMeasure]
    (μM : Measure (B.Levi ℝ)) [μM.IsHaarMeasure]
    (ν : Measure (B.unipotentRadical ℝ)) [ν.IsHaarMeasure]
    (κ : Measure (unitaryCompact ℝ n)) [κ.IsHaarMeasure] :
    ArchimedeanParabolicConstantTermDescentStatement B μG μM (unitaryCompact ℝ n)
      (ν.prod κ) := by
  let : LocallyCompactSpace (B.unipotentRadical ℝ) := B.unipotentRadicalLocallyCompactSpace ℝ
  obtain ⟨c, hc, hG, _⟩ := RealParabolicHaar.realParabolicHaar n B μG μM ν κ
    inferInstance inferInstance inferInstance inferInstance
  exact archimedeanParabolicConstantTermDescent_of_product B (unitaryCompact ℝ n) μG μM ν κ c hc hG

/-- Ordinary parabolic descent over `ℂ` through the explicit constant term, for
any ambient and Levi Haar measures and Haar measures on the radical and on the
unitary group. -/
theorem complexArchimedeanParabolicConstantTermDescent
    (μG : Measure (GeneralLinear n ℂ)) [μG.IsHaarMeasure]
    (μM : Measure (B.Levi ℂ)) [μM.IsHaarMeasure]
    (ν : Measure (B.unipotentRadical ℂ)) [ν.IsHaarMeasure]
    (κ : Measure (unitaryCompact ℂ n)) [κ.IsHaarMeasure] :
    ArchimedeanParabolicConstantTermDescentStatement B μG μM (unitaryCompact ℂ n)
      (ν.prod κ) := by
  let : LocallyCompactSpace (B.unipotentRadical ℂ) := B.unipotentRadicalLocallyCompactSpace ℂ
  obtain ⟨c, hc, hG, _⟩ := ComplexParabolicHaar.complexParabolicHaar n B μG μM ν κ
    inferInstance inferInstance inferInstance inferInstance
  exact archimedeanParabolicConstantTermDescent_of_product B (unitaryCompact ℂ n) μG μM ν κ c hc hG

end RealComplex

end Langlands.BaseChange
