import Langlands.Covering.KazhdanPatterson.KPParabolicOrbit
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentParabolicIwasawaProof
import Langlands.BaseChange.FiniteAlgebraAnalyticNorm
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Simultaneous normalized orbital transfer to an idempotent centralizer -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory Set QuotientIntegration _root_.Topology HarmonicAnalysis
open UnitConjugation UnitConjugation.IdempotentCentralizer
open HarmonicAnalysis.LinearHaarScaling.Internal (absE absE_ne_top)
open scoped ENNReal

universe u v

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]

/-- The nonnegative square root of the modulus of the distinguished adjoint coefficient. -/
def kpLieDelta (x : A) : ℝ := Real.sqrt (absE (adjointEta F x)).toReal

variable {e : A} [CharZero F] [IsSemisimpleRing A]

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)
local notation "Upper" => offDiagonalCorner F e

theorem kpLieDelta_idempotent (he : IsIdempotentElem e) (X : Levi)
    (hX : (X : A) ∈ regularSet F A) :
    kpLieDelta F (X : A) = kpLieDelta F X * (absE (upperCornerAdjoint F X).det).toReal := by
  unfold kpLieDelta
  rw [adjointEtaAbs_idempotent F he X hX, ENNReal.toReal_mul, ENNReal.toReal_pow,
    Real.sqrt_mul ENNReal.toReal_nonneg, Real.sqrt_sq ENNReal.toReal_nonneg]

variable [TopologicalSpace A] [IsModuleTopology F A] [IsTopologicalRing A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  [MeasurableSpace (Subalgebra.centralizer F ({e} : Set A))ˣ]
  [BorelSpace (Subalgebra.centralizer F ({e} : Set A))ˣ]

/-- A single test transformation works on all regular Levi elements, with the
stabilizer measures identified by the inclusion. -/
theorem kpParabolicTransfer (he : IsIdempotentElem e)
    (μG : Measure Aˣ) [μG.IsHaarMeasure] (μM : Measure Leviˣ) [μM.IsHaarMeasure] :
    ∃ T : SchwartzBruhat A → SchwartzBruhat Levi,
      ∀ (X : Levi) (hX : (X : A) ∈ regularSet F A)
        [MeasurableSpace (LeftQuotient (conjugationCentralizer X))]
        [BorelSpace (LeftQuotient (conjugationCentralizer X))]
        [MeasurableSpace (LeftQuotient (conjugationCentralizer (X : A)))]
        [BorelSpace (LeftQuotient (conjugationCentralizer (X : A)))]
        (μH : Measure (conjugationCentralizer (X : A))) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
        (μJ : Measure (conjugationCentralizer X)) [μJ.IsHaarMeasure] [μJ.IsMulRightInvariant],
        MeasurePreserving (conjugationCentralizerEquiv he X hX) μJ μH →
        ∀ (νG : Measure (LeftQuotient (conjugationCentralizer (X : A))))
          (νM : Measure (LeftQuotient (conjugationCentralizer X))),
          IsCompatible _ μG μH νG → IsCompatible _ μM μJ νM →
          ∀ hνG : OrbitalIntegralConverges (X : A) νG,
          ∃ hνM : OrbitalIntegralConverges X νM, ∀ f : SchwartzBruhat A,
            kpLieDelta F X • orbitalDistribution X νM hνM (T f) =
              kpLieDelta F (X : A) • orbitalDistribution (X : A) νG hνG f := by
  obtain ⟨K, hK, hfac⟩ := idempotentParabolicIwasawa F A e he
  have : CompactOpenExhaustion A := compactOpenExhaustion_of_finiteDimensional F A
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  have : ProperSpace A := FiniteDimensional.proper F A
  have : ProperSpace Upper := FiniteDimensional.proper F _
  let : MeasurableSpace A := borel A
  have : BorelSpace A := ⟨rfl⟩
  let μ₀ : Measure Upper := Measure.addHaar
  have : μ₀.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar : Measure Upper).IsAddHaarMeasure
  let μK := μG.comap (K.toSubgroup.subtype : K →* Aˣ)
  have : μK.IsHaarMeasure :=
    Measure.IsHaarMeasure.comap (mH := inferInstance) (f := K.toSubgroup.subtype) μG
      K.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨c, hc₀, hcTop, hc⟩ := kpParabolicFactorization_exists F he K hK hfac μG μM μ₀
  let P (f : SchwartzBruhat A) :=
    parabolicConstantTerm F he μ₀ (compactConjugationAverage (K : Set Aˣ) hK μK f)
  refine ⟨fun f => ((c.toReal : ℂ)⁻¹) • P f, ?_⟩
  intro X hX _ _ _ _ μH _ _ μJ _ _ hE νG νM hG hM hνG
  have hmap := kpMapParabolicOrbit F he X hX K hK μG μM μ₀ c hc μH μJ hE νG νM hG hM
  have hδ : upperAdjointModulus F X ≠ ∞ := absE_ne_top _
  have : ProperSpace Levi := FiniteDimensional.proper F _
  have : IsModuleTopology F Levi := UnitConjugation.isModuleTopology_submodule (Levi).toSubmodule
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Levi)
  have : SecondCountableTopology Leviˣ := hval.isEmbedding.secondCountableTopology
  have : LocallyCompactSpace Leviˣ := hval.locallyCompactSpace
  have : LocallyCompactSpace (LeftQuotient (conjugationCentralizer X)) :=
    leftQuotient_locallyCompactSpace _
  have : SecondCountableTopology (LeftQuotient (conjugationCentralizer X)) :=
    (leftQuotient_isOpenQuotientMap _).secondCountableTopology
  have : νM.Regular := hM.regular
  obtain ⟨hνM, hTerm⟩ := idempotentParabolicOrbitalIntegral F X K he hK νG νM μ₀ μK
    (upperAdjointModulus F X * c) (ENNReal.mul_ne_top hδ hcTop) hmap hνG
  refine ⟨hνM, fun f => ?_⟩
  have hcf : (c.toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ENNReal.toReal_pos hc₀ hcTop).ne'
  rw [map_smul, show orbitalDistribution X νM hνM (P f) = _ from hTerm f,
    kpLieDelta_idempotent F he X hX, ENNReal.toReal_mul, upperAdjointModulus]
  simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_mul]
  field_simp

end Langlands.KazhdanPatterson
