import Langlands.Analysis.Meromorphic.CompactJetIntegralNormalization
import Langlands.Covering.KazhdanPatterson.KPBanachComplexPolarNormalization
import Langlands.Covering.KazhdanPatterson.KPBanachRealAngleNormalization
import Langlands.Representation.NormalizedIntertwining.Archimedean.RankOneJetIntegralContinuations

/-! # Normalized rank-one integrals on compact test jets -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Analysis
open LocalFactor.Archimedean
open NormalizedIntertwining.Archimedean
open RealRankOneFourier ComplexRankOne

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
  [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F]

local notation "U" => Set.ofPred (fun u : ℂ => -1 < Complex.re u)
local notation "C" => Set.ofPred (fun u : ℂ => 0 < Complex.re u)

private theorem isOpen_rootHalfPlane : IsOpen U :=
  isOpen_lt continuous_const Complex.continuous_re

private theorem isPreconnected_rootHalfPlane : IsPreconnected U :=
  (convex_halfSpace_gt Complex.reCLM.toLinearMap.isLinear (-1 : ℝ)).isPreconnected

private theorem convergentRootHalfPlane_mem_nhds_one : C ∈ 𝓝 (1 : ℂ) :=
  (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).mem_nhds
    (by norm_num [mem_ofPred_eq] : (1 : ℂ) ∈ C)

private theorem complexToReal_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [hR : NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] :
    (NormedSpace.complexToReal : NormedSpace ℝ E) = hR := by
  apply NormedSpace.ext
  funext r x
  exact IsScalarTower.algebraMap_smul ℂ r x

/-- In the cotangent chart, a holomorphic operator on compact jets evaluates the
gamma-normalized real root integral on jets satisfying the endpoint condition. -/
def KPRealRankOneJetNormalizationStatement
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] : Prop :=
  ∀ (K : Compacts W) (q : ℕ) (B : ℝ → W) (n : ℕ) (p : Fin 2),
    1 < q → ContDiff ℝ 1 B →
      ∃ T : ℂ → CompactTestJetOperator (F := F) K q F, DifferentiableOn ℂ T U ∧
        ∀ j : compactTestJetSpace (F := F) K q,
          (p ≠ 0 → compactTestJetEval K q (B 0) j +
            compactTestJetEval K q (B Real.pi) j = 0) →
          ∀ u ∈ C, T u j = gammaReal.denominator ((n : ℂ) * u + (p.val : ℂ)) •
            ∫ x, cotangentMellinWeight u x • compactTestJetEval K q (B (cotangentAngle x)) j

theorem kpRealRankOneJetNormalization_spec [CompleteSpace F] :
    KPRealRankOneJetNormalizationStatement (W := W) (F := F) := by
  intro K q B n p hq hB
  let m (u : ℂ) := gammaReal.denominator ((n : ℂ) * u + (p.val : ℂ))
  have hm : Differentiable ℂ m :=
    gammaReal.entire.comp ((differentiable_id.const_mul (n : ℂ)).add_const (p.val : ℂ))
  have hd : TruncatedMellin.denominator (0 + 1) =
      fun u => 1 * ∏ a ∈ ({0} : Finset ℂ), (u - a) := by
    funext u
    simp [TruncatedMellin.denominator]
  have hT : HasCompactJetIntegralContinuation F K q volume (B ∘ cotangentAngle)
      cotangentMellinWeight (fun u => 1 * ∏ a ∈ ({0} : Finset ℂ), (u - a)) U C := by
    simpa only [hd, Nat.zero_add, Nat.cast_one] using
      hasCompactJetIntegralContinuation_cotangent (F := F) K q 0 hq hB
  obtain ⟨T, hTD, _, hT⟩ := hT.normalize {0} one_ne_zero isOpen_rootHalfPlane
    isPreconnected_rootHalfPlane (by norm_num [mem_ofPred_eq] : (1 : ℂ) ∈ U)
    convergentRootHalfPlane_mem_nhds_one (by norm_num)
    (by intro a ha; simp_all) hm.differentiableOn
  refine ⟨T, hTD, fun j hp u hu => ?_⟩
  let A (θ : ℝ) := compactTestJetEval K q (B θ) j
  have hA : ContDiff ℝ 1 A := by
    obtain ⟨f, hf⟩ := j.property
    have hj : compactTestJet K q f = j := Subtype.ext hf
    have hf' : ContDiff ℝ 1 f := f.contDiff.of_le (by exact_mod_cast hq.le)
    simpa [A, ← hj, Function.comp_def] using hf'.comp hB
  obtain ⟨hRD, hRC⟩ := kpBanachRealAngleNormalization_spec (E := F) n p A
    (by rw [complexToReal_eq]; exact hA) hp
  have hR (s : ℂ) (hs : s ∈ C) :
      kpBanachRealAngleNormalization n p A s =
        m s • ∫ x, cotangentMellinWeight s x • compactTestJetEval K q ((B ∘ cotangentAngle) x) j := by
    have hcot : HasCotangentAmplitude (fun x => cotangentMellinWeight s x • A (cotangentAngle x))
        A s := by
      intro θ hθ
      simp [cotangentMellinWeight, cotangentAngle_cotan hθ]
    have hvalue := hRC s hs
    have hchange := hcot.integral_eq_angleIntegral
    rw [complexToReal_eq (E := F)] at hvalue hchange
    exact hvalue.trans (congrArg (m s • ·) hchange.symm)
  have huU : u ∈ U := by
    change 0 < u.re at hu
    exact lt_trans (by norm_num) hu
  exact (hT j _ hRD hR huU).trans (hR u hu)

/-- In the polar chart, a holomorphic operator on compact jets evaluates the
gamma-normalized complex root integral whenever the jet's angular average is
the specified Fourier average of a smooth disk amplitude. -/
def KPComplexRankOneJetNormalizationStatement
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedSpace ℂ F] [SMulCommClass ℝ ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] : Prop :=
  ∀ (K : Compacts W) (q : ℕ) (B : ℝ × ℝ → W) (n : ℕ) (d : ℤ),
    2 < q → Continuous B → ContDiffOn ℝ 2 B (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)) →
      ∃ T : ℂ → CompactTestJetOperator (F := F) K q F, DifferentiableOn ℂ T U ∧
        ∀ (j : compactTestJetSpace (F := F) K q) (A : ℂ → F),
          ContinuousOn A (Metric.closedBall 0 1) →
          ContDiffOn ℝ 2 A (Metric.closedBall 0 (1 / 2)) →
          EqOn (polarAmplitudeAverage (fun a => compactTestJetEval K q (B a) j))
            (banachComplexAngularAverage d A) (Ioc 0 1) →
          ∀ u ∈ C, T u j =
            gammaComplex.denominator ((n : ℂ) * (u + (d.natAbs : ℂ) / 2)) •
              ∫ z, polarMellinWeight u z • compactTestJetEval K q (B (polarMellinCoordinates z)) j

theorem kpComplexRankOneJetNormalization_spec [CompleteSpace F] :
    KPComplexRankOneJetNormalizationStatement (W := W) (F := F) := by
  intro K q B n d hq hB hBS
  let m (u : ℂ) := gammaComplex.denominator ((n : ℂ) * (u + (d.natAbs : ℂ) / 2))
  let P : Finset ℂ := {0, -(1 / 2)}
  have hm : Differentiable ℂ m :=
    gammaComplex.entire.comp ((differentiable_id.add_const ((d.natAbs : ℂ) / 2)).const_mul (n : ℂ))
  have hd (u : ℂ) : TruncatedMellin.denominator (1 + 1) (2 * u) =
      4 * ∏ a ∈ P, (u - a) := by
    simp [P, TruncatedMellin.denominator, Fin.prod_univ_two, Finset.prod_insert]
    ring
  have hU : {u : ℂ | -((1 + 1 : ℕ) : ℝ) < (2 * u).re} = U := by
    ext u
    norm_num [mem_ofPred_eq, Complex.mul_re]
    constructor <;> intro h <;> linarith
  have hT : HasCompactJetIntegralContinuation F K q volume (B ∘ polarMellinCoordinates)
      polarMellinWeight (fun u => 4 * ∏ a ∈ P, (u - a)) U C := by
    simpa only [hd, hU] using
      hasCompactJetIntegralContinuation_polar (F := F) K q 1 hq hB hBS
  have hP (a : ℂ) (ha : a ∈ P) : a ∈ U := by
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl <;> norm_num [mem_ofPred_eq, Complex.div_re]
  obtain ⟨T, hTD, hTI, hT⟩ := hT.normalize P (by norm_num) isOpen_rootHalfPlane
    isPreconnected_rootHalfPlane (by norm_num [mem_ofPred_eq] : (1 : ℂ) ∈ U)
    convergentRootHalfPlane_mem_nhds_one (by norm_num [P]) hP hm.differentiableOn
  refine ⟨T, hTD, fun j A hA hA₂ hAvg u hu => ?_⟩
  obtain ⟨R, hRD, hRC⟩ := kpBanachComplexPolarNormalization_spec (E := F) n d A hA
    (by rw [complexToReal_eq]; exact hA₂)
  let J (p : ℝ × ℝ) := compactTestJetEval K q (B p) j
  have hJ : Continuous J := by
    have hE := contDiff_compactTestJetEval (F := F) K q 2 hq
    exact (hE.continuous.comp hB).clm_apply continuous_const
  have hM : (Ioc 0 1).indicator (polarAmplitudeAverage J) =
      (Ioc 0 1).indicator (banachComplexAngularAverage d A) := by
    funext t
    by_cases ht : t ∈ Ioc (0 : ℝ) 1
    · simpa only [indicator_of_mem ht] using hAvg ht
    · simp [ht]
  have hR (s : ℂ) (hs : s ∈ C) :
      R s = m s • ∫ z, polarMellinWeight s z • J (polarMellinCoordinates z) := by
    have hpolar : HasPolarAmplitude (fun z => polarMellinWeight s z • J (polarMellinCoordinates z))
        J s := by
      intro r hr θ hθ
      have h := Complex.polarCoord.right_inv (show (r, θ) ∈ Complex.polarCoord.target from ⟨hr, hθ⟩)
      rw [Complex.polarCoord_apply] at h
      have hn : ‖Complex.polarCoord.symm (r, θ)‖ = r := congrArg Prod.fst h
      have ha : Complex.arg (Complex.polarCoord.symm (r, θ)) = θ := congrArg Prod.snd h
      simp only [polarMellinWeight, polarMellinCoordinates, hn, ha]
    have hi := hTI s hs j
    have hchange := hpolar.integral_eq_mellin_of_continuous_amplitude hJ hi
    rw [hM, complexToReal_eq (E := F)] at hchange
    exact (hRC s hs).trans (congrArg (m s • ·) hchange.symm)
  have huU : u ∈ U := by
    change 0 < u.re at hu
    exact lt_trans (by norm_num) hu
  exact (hT j R hRD hR huU).trans (hR u hu)

end Langlands.KazhdanPatterson
