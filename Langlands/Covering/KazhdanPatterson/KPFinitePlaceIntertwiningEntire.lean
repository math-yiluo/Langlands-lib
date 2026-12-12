import Langlands.Covering.KazhdanPatterson.KPFinitePlaceSphericalIntegral
import Langlands.Covering.KazhdanPatterson.KPIntertwiningRationalityProof

/-! # Entire finite-place scalar intertwining integrals -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global Langlands.GeneralLinear Langlands.KTheory
open Langlands.Covering.GenuineAutomorphic GlobalClassFieldTheory.Reciprocity
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open Plancherel (finiteLaurentEvaluation finiteLaurentEvaluation_single)
open scoped Classical RestrictedProduct

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {m : ℕ}

private theorem differentiable_finiteLaurentEvaluation_of_units {r : ℕ} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] (z : X → Fin r → ℂˣ)
    (hz : ∀ i, Differentiable ℂ (fun x => (z x i : ℂ)))
    (p : AddMonoidAlgebra ℂ (Fin r → ℤ)) :
    Differentiable ℂ (fun x => finiteLaurentEvaluation (z x) p) := by
  induction p using AddMonoidAlgebra.induction_on with
  | of k =>
      have hprod (s : Finset (Fin r)) :
          Differentiable ℂ (fun x => ∏ i ∈ s, (z x i : ℂ) ^ k i) := by
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.prod_empty] using differentiable_const (c := (1 : ℂ))
        | insert i s hi hs =>
            have hi' := (hz i).zpow (m := k i) (Or.inl fun x => (z x i).ne_zero)
            simpa only [Finset.prod_insert hi] using hi'.fun_mul hs
      simpa only [AddMonoidAlgebra.of_apply, finiteLaurentEvaluation_single, one_mul,
        toAdd_ofAdd, Units.val_zpow_eq_zpow_val] using hprod Finset.univ
  | add p q hp hq =>
      simpa only [map_add] using hp.fun_add hq
  | smul a p hp =>
      simpa only [map_smul, smul_eq_mul] using hp.const_mul a

variable {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (m + 1)) A)
  (hA : ∀ a : A, a ^ n = 1) (v : FinitePlace K)

set_option hygiene false in
local notation "q" => (Sum.inl v : KTheory.NumberFieldPlace K)

set_option hygiene false in
local notation "Fv" => AbsoluteValue.Completion (NumberField.HeightOneSpectrum.adicAbv K v)

set_option hygiene false in
local notation "hϖ" => kpFiniteUniformizer_isUniformizingElement v

variable (C : CentralTwoCocycle (GeneralLinear (m + 1) Fv) (rootsOfUnity n Fv))
  (hn : (n : Fv) ≠ 0) (B : LocalSplitData (projection C))
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n Fv)}
  (P : KPPrincipalSeriesCharacter C B ε) (e : (D.localCocycle q).Extension ≃* C.Extension)
  (H : Fvˣ →* Fvˣ →* rootsOfUnity n Fv) (c : ℤ)
  (hC : ∀ b : rootsOfUnity n Fv, b ^ n = 1)
  (hσ : ∀ t u : Fin (m + 1) → Fvˣ, C (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

set_option maxHeartbeats 600000 in
/-- Pulling a Laurent-regularized scalar intertwining integral back along the finite
place's exponential height parameter gives an entire numerator. -/
theorem kpFinitePlaceIntertwiningEntire_of_scalarValue
    (he : ∀ y, projection C (e y) = projection (D.localCocycle q) y)
    (μ : @Measure Fv (borel _)) (hμ : letI : MeasurableSpace Fv := borel _; μ.IsAddHaarMeasure)
    (w : Equiv.Perm (Fin (m + 1))) (a x : D.RestrictedLocalCovers)
    (hg : projection C ((e (a q))⁻¹) = permutation (m + 1) Fv w)
    (f : letI := B.topology; (P.principalSeries hn).obj) :
    letI : MeasurableSpace Fv := borel _
    ∃ G : (Fin (m + 1) → ℂ) → ℂ, Differentiable ℂ G ∧
      ∀ ν : Fin (m + 1) → ℂ,
        let z := fun i => kpFiniteHeightParameter v (ν i)
        z ∈ kpUnramifiedConvergenceChamber hϖ P H c hC hσ w →
        let F := kpIntertwiningLocalFactor D hA ν w a x q (fun y => P.scalarValue hn f (e y))
        let μ₀ := Measure.pi fun _ : permutationInversions (m + 1) w⁻¹ => μ
        Integrable F μ₀ ∧ G ν = kpIntertwiningRegularizingFactor (kpFiniteUniformizer v) w
          (kpUnramifiedRootCharacters hϖ P H c hC hσ z) * ∫ b, F b ∂μ₀ := by
  let : MeasurableSpace Fv := borel _
  let : TopologicalSpace C.Extension := B.topology
  let z (ν : Fin (m + 1) → ℂ) (i : Fin (m + 1)) := kpFiniteHeightParameter v (ν i)
  obtain ⟨p, hp⟩ := exists_isKPRegularizedPolynomialFamily hϖ hn H c hC hσ P hg μ hμ
  refine ⟨fun ν => finiteLaurentEvaluation (z ν) (p f (e (x q))),
    differentiable_finiteLaurentEvaluation_of_units z (fun i => ?_) _, ?_⟩
  · change Differentiable ℂ fun ν : Fin (m + 1) → ℂ => Complex.exp (_ * ν i)
    exact Complex.differentiable_exp.comp ((differentiable_apply i).const_mul _)
  · intro ν zν hν F μ₀
    obtain ⟨I, hI⟩ := exists_hasKPIntertwiningIntegral_of_mem_chamber
      hϖ hn H c hC hσ P hg μ hμ hν
    have hcompare := kpFinitePlaceIntertwiningIntegral_of_scalarValue D hA v C hn B P e
      he μ hμ ν w a x hg f
    have hvalue := hI (P.unramifiedSectionEquiv hϖ hn zν f) (e (x q))
    refine ⟨hcompare.1.mpr hvalue.1, ?_⟩
    change finiteLaurentEvaluation zν (p f (e (x q))) = _
    exact (hp zν hν I hI f (e (x q))).trans
      (congrArg (fun y : ℂ => kpIntertwiningRegularizingFactor (kpFiniteUniformizer v) w
        (kpUnramifiedRootCharacters hϖ P H c hC hσ zν) * y)
        (hvalue.2.trans hcompare.2.symm))

end Langlands.KazhdanPatterson
