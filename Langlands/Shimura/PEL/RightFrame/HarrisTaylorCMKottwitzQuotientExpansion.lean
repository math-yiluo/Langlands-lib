import Langlands.Shimura.PEL.HarrisKottwitzGeometricSide
import Langlands.Shimura.Unitary.HarrisLevelFreeSmall
import Langlands.TraceFormula.CompactTwistedTraceGeometry
import Langlands.Shimura.PEL.HarrisKottwitzQuotient

/-! # The finite geometric expansion on the Harris quotient

The compact quotient trace formula can use the representatives and Haar
measures of `KottwitzGlobal.GeometricSide`. Its orbital integrals agree with
those of a compactly supported test that agrees with `orbitTest` on rational
orbits.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzGlobal

open MeasureTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped CompactlySupported

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  (σ : AlgebraInvolution ℚ A)

local notation "H" => QuotientPoints σ
local notation "Λ" => rationalSubgroup σ

/-- Ordinary conjugacy in the rational group agrees with conjugacy by its image
in the quotient by positive real scalars. -/
theorem isTwistedConjugate_rationalPoint_iff (a b : σ.similitudes) :
    IsTwistedConjugate Λ (MonoidHom.id H) (rationalPoint σ a) (rationalPoint σ b) ↔
      IsConj a b := by
  constructor
  · rintro ⟨_, ⟨q, rfl⟩, h⟩
    refine isConj_iff.mpr ⟨q⁻¹, rationalPoint_injective σ ?_⟩
    simpa only [map_mul, map_inv, inv_inv, MonoidHom.id_apply] using h
  · intro h
    obtain ⟨q, hq⟩ := isConj_iff.mp h
    refine ⟨rationalPoint σ q⁻¹, ⟨_, rfl⟩, ?_⟩
    simpa only [MonoidHom.id_apply, map_inv, inv_inv, map_mul] using
      congrArg (rationalPoint σ) hq

variable [T2Space (QuotientPoints σ)] [LocallyCompactSpace (QuotientPoints σ)]
  [SecondCountableTopology (QuotientPoints σ)] [DiscreteTopology (rationalSubgroup σ)]
  (μ : Measure (QuotientPoints σ)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (ν : Measure (LeftQuotient (rationalSubgroup σ)))
  (hν : IsCompatible (rationalSubgroup σ) μ Measure.count ν)

/-- The integrated right action of a test on the quotient by the rational subgroup. -/
def quotientIntegratedAction (F : C_c(H, ℂ)) : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν := by
  letI : T2Space (LeftQuotient Λ) :=
    leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  letI : ν.Regular := hν.regular
  exact integratedIsometricAction μ (quotientRightRegular Λ ν hν.right_invariant)
    (norm_quotientRightRegular_apply Λ ν hν.right_invariant)
    (aestronglyMeasurable_quotientRightRegular_apply Λ ν hν.right_invariant μ) F
    (F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport)

set_option maxHeartbeats 850000 in
/-- The trace of a trace-class quotient test on a compact quotient is the
geometric sum for any compatible package of representatives and measures. -/
theorem GeometricSide.value_eq_quotientTrace [CompactSpace (LeftQuotient Λ)]
    {fInf : σ.Points ℝ → ℂ} {φ : σ.FiniteAdelicPoints → ℂ}
    (S : GeometricSide σ μ fInf φ) (F : C_c(H, ℂ))
    (hF : ∀ (γ : σ.similitudes) (g : H),
      F (g⁻¹ * rationalPoint σ γ * g) =
        orbitTest σ fInf φ γ (g⁻¹ * rationalPoint σ γ * g))
    (htrace : IsTraceClass (quotientIntegratedAction σ μ ν hν F)) :
    S.value = operatorTrace (quotientIntegratedAction σ μ ν hν F) := by
  let : T2Space (LeftQuotient Λ) :=
    leftQuotient_t2Space Λ Subgroup.isClosed_of_discreteTopology
  let : ν.Regular := hν.regular
  let e := ContinuousMulEquiv.refl H
  have he (x : H) : e x ∈ Λ ↔ x ∈ Λ := Iff.rfl
  have heq : (⇑(quotientAutomorphism Λ e he).symm : LeftQuotient Λ → LeftQuotient Λ) = id := by
    funext q
    induction q using Quotient.inductionOn
    rfl
  have hpres : MeasurePreserving (quotientAutomorphism Λ e he).symm ν ν := by
    rw [heq]
    exact MeasurePreserving.id ν
  have htid : twistOperator Λ e he ν hpres = ContinuousLinearMap.id ℂ (Lp ℂ 2 ν) := by
    refine ContinuousLinearMap.ext fun v => Lp.ext
      ((twistOperator_coeFn Λ e he ν hpres v).trans (Filter.Eventually.of_forall fun q => ?_))
    rw [heq]
    rfl
  let π := quotientRightRegular Λ ν hν.right_invariant
  have hdiag := (integrable_twistedKernelDiagonal_and_operatorTrace_eq μ Λ ν hν e he hpres
    π (norm_quotientRightRegular_apply Λ ν hν.right_invariant)
    (aestronglyMeasurable_quotientRightRegular_apply Λ ν hν.right_invariant μ)
    (quotientRightRegular_coeFn Λ ν hν.right_invariant) F (by
      rw [htid, ContinuousLinearMap.comp_id]
      exact htrace)).2
  rw [htid, ContinuousLinearMap.comp_id] at hdiag
  let r (i : Fin S.count) : Λ := ⟨rationalPoint σ (S.rep i), ⟨_, rfl⟩⟩
  have hdistinct (i j : Fin S.count)
      (h : IsTwistedConjugate Λ (MonoidHom.id H) (r i : H) (r j : H)) : i = j :=
    S.distinct i j ((isTwistedConjugate_rationalPoint_iff σ _ _).mp h)
  have hcovers (q : Λ) (hq : ∃ g : H, F (g⁻¹ * (q : H) * MonoidHom.id H g) ≠ 0) :
      ∃ i, IsTwistedConjugate Λ (MonoidHom.id H) (r i : H) (q : H) := by
    obtain ⟨γ, hγ⟩ := q.property
    obtain ⟨g, hg⟩ := hq
    rw [← hγ, MonoidHom.id_apply, hF] at hg
    obtain ⟨i, hi⟩ := S.covers γ ⟨g, hg⟩
    rw [← hγ]
    exact ⟨i, (isTwistedConjugate_rationalPoint_iff σ _ _).mpr hi⟩
  have hvol (i : Fin S.count) : S.rationalQuotientMeasure i Set.univ ≠ ⊤ := by
    let := compactSpace_twistedCentralizerQuotient Λ (MonoidHom.id H) continuous_id
      (fun _ hx => hx) (r i)
    let : (S.rationalQuotientMeasure i).Regular := (S.rationalCompatible i).regular
    exact (isCompact_univ.measure_lt_top («μ» := S.rationalQuotientMeasure i)).ne
  have hsupp := exists_isCompact_twistedSupport_of_compactSpace Λ
    Subgroup.isClosed_of_discreteTopology (MonoidHom.id H) F
  obtain ⟨hsum, _⟩ := hasSum_twistedOrbitalIntegral_of_isCompatible μ Λ ν hν
    (MonoidHom.id H) continuous_id (fun _ hx => hx) F hsupp r hdistinct hcovers
    S.centralizerMeasure S.quotientMeasure S.rationalQuotientMeasure S.compatible
    S.rationalCompatible hvol
  have horbit (i : Fin S.count) :
      orbitalIntegral (rationalPoint σ (S.rep i)) (S.quotientMeasure i) F =
        orbitalIntegral (rationalPoint σ (S.rep i)) (S.quotientMeasure i)
          (orbitTest σ fInf φ (S.rep i)) := by
    apply integral_congr_ae
    refine Filter.Eventually.of_forall (fun q => ?_)
    induction q using Quotient.inductionOn with
    | _ g => exact hF (S.rep i) g
  have hsum' := (hasSum_fintype _).unique hsum
  change (∑ i, ((S.rationalQuotientMeasure i Set.univ).toReal : ℂ) *
    orbitalIntegral (rationalPoint σ (S.rep i)) (S.quotientMeasure i) F) = _ at hsum'
  rw [show (∑ i, ((S.rationalQuotientMeasure i Set.univ).toReal : ℂ) *
    orbitalIntegral (rationalPoint σ (S.rep i)) (S.quotientMeasure i) F) = S.value from
      Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (horbit i)] at hsum'
  exact hsum'.trans hdiag.symm

end Langlands.Shimura.KottwitzGlobal
