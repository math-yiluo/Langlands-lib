import Langlands.Representation.NormalizedIntertwining.Normalized
import Langlands.Representation.NormalizedIntertwining.PresentationComparison
import Langlands.Representation.RankinSelberg.NormalizedZetaEvaluation
import Langlands.Representation.RankinSelberg.LanglandsLFactor
import Langlands.Representation.NormalizedIntertwining.PresentationUniqueness
import Langlands.Representation.NormalizedIntertwining.NormalizedValueUniqueness

/-!
# Uniqueness of normalized intertwining values

Two regular presentations of the normalized standard intertwiner give the same value.
The uniqueness of the weak integral and of the Rankin–Selberg factors gives agreement
on a common convergence chamber. The compact-chart identity theorem then gives equality
after clearing denominators everywhere.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory Plancherel Polynomial

universe uF uV

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {B : BlockShape N}

section Chamber

variable {m : ℕ}

/-- The convergence chamber with lower bound `c` on the real parts of the inversion
differences. -/
def convergenceChamber (σ : Equiv.Perm (Fin m)) (c : ℝ) : Set (Fin m → ℂ) :=
  {s | ∀ ij ∈ permutationInversions m σ, c < (s ij.1 - s ij.2).re}

theorem isOpen_convergenceChamber (σ : Equiv.Perm (Fin m)) (c : ℝ) :
    IsOpen (convergenceChamber σ c) :=
  isOpen_inversionChamber σ c

theorem convergenceChamber_nonempty (σ : Equiv.Perm (Fin m)) (c : ℝ) :
    (convergenceChamber σ c).Nonempty :=
  exists_inversionChamber σ c

private theorem analyticAt_parameterDifference (i j : Fin m) (s : Fin m → ℂ) :
    AnalyticAt ℂ (fun t => t i - t j) s :=
  ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) i).analyticAt s).sub
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) j).analyticAt s)

theorem analyticOnNhd_normalizingNumerator (σ : Equiv.Perm (Fin m))
    (L : Fin m → Fin m → ℂ[X]) :
    AnalyticOnNhd ℂ (normalizingNumerator T σ L) Set.univ := by
  intro s _
  apply Finset.analyticAt_fun_prod
  intro ij _
  have harg : AnalyticAt ℂ (fun t => 1 + t ij.1 - t ij.2) s :=
    (analyticAt_const.add
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) ij.1).analyticAt s)).sub
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin m => ℂ) ij.2).analyticAt s)
  exact (RankinSelberg.analyticAt_polynomial_spectralPoint T.residueCardinality
    T.residueCardinality_gt_one (L ij.1 ij.2) (1 + s ij.1 - s ij.2)).comp
      (f := fun t : Fin m → ℂ => 1 + t ij.1 - t ij.2) harg

theorem analyticOnNhd_normalizingDenominator (σ : Equiv.Perm (Fin m))
    (L : Fin m → Fin m → ℂ[X]) (e : Fin m → Fin m → ℂˣ × ℤ) :
    AnalyticOnNhd ℂ (normalizingDenominator T σ L e) Set.univ := by
  intro s _
  apply Finset.analyticAt_fun_prod
  intro ij _
  have hpoly := RankinSelberg.analyticAt_polynomial_spectralPoint T.residueCardinality
    T.residueCardinality_gt_one (L ij.1 ij.2) (s ij.1 - s ij.2)
  have he := LocalFactor.epsilonMonomial_analyticAt T.residueCardinality
    T.residueCardinality_real_pos (e ij.1 ij.2).1 (e ij.1 ij.2).2 (s ij.1 - s ij.2)
  exact (hpoly.mul he).comp (f := fun t : Fin m → ℂ => t ij.1 - t ij.2)
    (analyticAt_parameterDifference ij.1 ij.2 s)

end Chamber

section PairFactors

variable {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {σ : Equiv.Perm (Fin B.length)} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
  {L L' : Fin B.length → Fin B.length → ℂ[X]}
  {e e' : Fin B.length → Fin B.length → ℂˣ × ℤ}

private theorem blockPairLPolynomial_coeff_zero {n t : ℕ}
    {α : letI := F.canonicalTopologicalData.topology;
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {β : letI := F.canonicalTopologicalData.topology;
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)}
    {P : ℂ[X]} (h : IsBlockPairLPolynomial.{uF, uV} F ψ ν α β P) : P.coeff 0 = 1 := by
  cases n <;> cases t
  all_goals first | exact False.elim h | exact RankinSelberg.IsLanglandsPairLPolynomial.coeff_zero h

private theorem blockPairFactors_unique {n t : ℕ}
    {α : letI := F.canonicalTopologicalData.topology;
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
    {β : letI := F.canonicalTopologicalData.topology;
      SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear t F.Carrier)}
    {P P' : ℂ[X]} {c c' : ℂˣ × ℤ}
    (hP : IsBlockPairLPolynomial.{uF, uV} F ψ ν α β P)
    (hP' : IsBlockPairLPolynomial.{uF, uV} F ψ ν α β P')
    (hc : IsBlockPairEpsilonFactor.{uF, uV} F ψ ν α β c)
    (hc' : IsBlockPairEpsilonFactor.{uF, uV} F ψ ν α β c') :
    P = P' ∧ c = c' := by
  cases n <;> cases t
  all_goals first | exact False.elim hP |
    exact ⟨RankinSelberg.IsLanglandsPairLPolynomial.unique hP hP',
      RankinSelberg.IsLanglandsPairEpsilonFactor.unique hc hc'⟩

/-- The normalizing numerator and denominator are determined by the block
representations and the inversion pairs. -/
theorem IsInversionPairFactors.normalizingFunctions_eq
    (h : IsInversionPairFactors F ψ ν σ π L e)
    (h' : IsInversionPairFactors F ψ ν σ π L' e') :
    normalizingNumerator F.canonicalTopologicalData σ L =
      normalizingNumerator F.canonicalTopologicalData σ L' ∧
    normalizingDenominator F.canonicalTopologicalData σ L e =
      normalizingDenominator F.canonicalTopologicalData σ L' e' := by
  have hpair := fun ij hij => blockPairFactors_unique (h ij hij).1 (h' ij hij).1
    (h ij hij).2 (h' ij hij).2
  constructor <;> funext s <;> apply Finset.prod_congr rfl
  · intro ij hij
    rw [(hpair ij hij).1]
  · intro ij hij
    rw [(hpair ij hij).1, (hpair ij hij).2]

/-- The normalizing numerator is nonzero throughout a sufficiently positive
convergence chamber. -/
theorem IsInversionPairFactors.exists_normalizingNumerator_ne_zero
    (h : IsInversionPairFactors F ψ ν σ π L e) :
    ∃ c : ℝ, ∀ s ∈ convergenceChamber σ c,
      normalizingNumerator F.canonicalTopologicalData σ L s ≠ 0 := by
  let T := F.canonicalTopologicalData
  have hbound (ij : permutationInversions B.length σ) :
      ∃ c : ℝ, ∀ z : ℂ, c < z.re →
        (L ij.val.1 ij.val.2).eval (RankinSelberg.spectralPoint T.residueCardinality z) ≠ 0 := by
    apply RankinSelberg.exists_rightHalfPlane_eval_spectralPoint_ne_zero T.residueCardinality_gt_one
    rw [← Polynomial.coeff_zero_eq_eval_zero,
      blockPairLPolynomial_coeff_zero (h ij.val ij.property).1]
    exact one_ne_zero
  choose c hc using hbound
  obtain ⟨M, hM⟩ := (Set.finite_range c).bddAbove
  refine ⟨M, fun s hs => Finset.prod_ne_zero_iff.mpr (fun ij hij => ?_)⟩
  apply hc ⟨ij, hij⟩
  have hle : c ⟨ij, hij⟩ ≤ M := hM ⟨⟨ij, hij⟩, rfl⟩
  have hlt := hs ij hij
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re] at hlt ⊢
  linarith

end PairFactors

section Values

variable {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
  {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
  {σ : Equiv.Perm (Fin B.length)} {π : Blocks.{uF, max uF uV} F.canonicalTopologicalData B}
  {P Q : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}

set_option maxHeartbeats 1000000 in
/-- Every regular value of a presentation of the normalized family agrees with the
value of any other regular presentation. -/
theorem IsNormalizedPresentation.value_eq
    (hP : IsNormalizedPresentation F ψ ν σ π P)
    (hQ : IsNormalizedPresentation F ψ ν σ π Q) {s : Fin B.length → ℂ}
    (hsP : P.IsRegularAt s) (hsQ : Q.IsRegularAt s) : P.value s = Q.value s := by
  obtain ⟨L, e, P₀, hL, ⟨cP, hcP⟩, hP⟩ := hP
  obtain ⟨L', e', Q₀, hL', ⟨cQ, hcQ⟩, hQ⟩ := hQ
  obtain ⟨hnum, hden⟩ := hL.normalizingFunctions_eq hL'
  rw [← hnum, ← hden] at hQ
  obtain ⟨c, hc⟩ := hL.exists_normalizingNumerator_ne_zero
  let W := convergenceChamber σ (max (max cP cQ) c)
  have hcross : ∀ t, Q.denAt t • P.num t = P.denAt t • Q.num t := by
    apply P.smul_num_eq_of_isOpen Q Q.denAt P.denAt
      (analyticOnNhd_regularEval _ _) (analyticOnNhd_regularEval _ _)
      (U := W) (isOpen_convergenceChamber _ _) (convergenceChamber_nonempty _ _)
    intro t ht
    have hPt : t ∈ convergenceChamber σ cP :=
      fun ij hij => ((le_max_left cP cQ).trans (le_max_left _ _)).trans_lt (ht ij hij)
    have hQt : t ∈ convergenceChamber σ cQ :=
      fun ij hij => ((le_max_right cP cQ).trans (le_max_left _ _)).trans_lt (ht ij hij)
    have hct : t ∈ convergenceChamber σ c := fun ij hij => (le_max_right _ _).trans_lt (ht ij hij)
    obtain ⟨hP₀, hMP⟩ := hcP t hPt
    obtain ⟨hQ₀, hMQ⟩ := hcQ t hQt
    let := F.canonicalTopologicalData.topology
    let : MeasurableSpace F.Carrier := borel F.Carrier
    have hM := hMP.unique hMQ
    let a := normalizingNumerator F.canonicalTopologicalData σ L t
    let b := normalizingDenominator F.canonicalTopologicalData σ L e t
    have hscale {R U : RationalFamily π (permutedBlocks σ π) id (permutedParameter σ)}
        (hU : U.IsRegularAt t) (hR : (a * U.denAt t) • R.num t =
          (R.denAt t * b) • U.num t) :
        a • R.num t = R.denAt t • (b • U.value t) := by
      change U.denAt t ≠ 0 at hU
      have hleft : (U.denAt t)⁻¹ * (a * U.denAt t) = a := by field_simp
      have hright : (U.denAt t)⁻¹ * (R.denAt t * b) =
          R.denAt t * (b * (U.denAt t)⁻¹) := by ring
      simpa only [RationalFamily.value, smul_smul, hleft, hright] using
        congrArg (fun A => (U.denAt t)⁻¹ • A) hR
    apply smul_right_injective _ (hc t hct)
    calc
      a • (Q.denAt t • P.num t) = Q.denAt t • (a • P.num t) := by
        rw [smul_smul, smul_smul, mul_comm]
      _ = Q.denAt t • (P.denAt t • (b • P₀.value t)) := by rw [hscale hP₀ (hP t)]
      _ = P.denAt t • (Q.denAt t • (b • Q₀.value t)) := by
        simp only [hM, smul_smul, mul_left_comm (Q.denAt t) (P.denAt t) b]
      _ = a • (P.denAt t • Q.num t) := by
        rw [← hscale hQ₀ (hQ t), smul_smul, smul_smul, mul_comm]
  change P.denAt s ≠ 0 at hsP
  change Q.denAt s ≠ 0 at hsQ
  apply smul_right_injective _ (mul_ne_zero hsP hsQ)
  simp only [RationalFamily.value, smul_smul]
  have hp : P.denAt s * Q.denAt s * (P.denAt s)⁻¹ = Q.denAt s := by field_simp
  have hq : P.denAt s * Q.denAt s * (Q.denAt s)⁻¹ = P.denAt s := by field_simp
  rw [hp, hq, hcross s]

end Values

end Langlands.NormalizedIntertwining
