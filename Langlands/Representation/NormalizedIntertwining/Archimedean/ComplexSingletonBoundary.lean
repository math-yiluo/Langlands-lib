import Langlands.Analysis.HolomorphicLinearContinuation
import Langlands.LocalFactor.Archimedean.GammaSimplePoles
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonNormalizedSwap
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonStrictIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedValueUniqueness

/-! # Nonvanishing of regular complex adjacent singleton values -/

noncomputable section

open MeasureTheory Set
open scoped Matrix.Norms.Operator NNReal Topology

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {i j : Fin n} {π : Blocks ℂ (singletons n)}

private theorem complex_singleton_pair_denominator (x y : ComplexCharacterData) (z : ℂ) :
    (complexPairLFactor [x] [y.inverse]).denominator z =
      gammaComplex.denominator (z + x.exponent - y.exponent + ((x.weight - y.weight).natAbs : ℂ) / 2) := by
  rw [complexPairLFactor, show complexPairBlocks [x] [y.inverse] = [x.mul y.inverse] from rfl,
    complexLFactor_singleton]
  change (Complex.Gammaℂ (z + ((x.mul y.inverse).exponent +
    ((x.mul y.inverse).weight.natAbs : ℂ) / 2)))⁻¹ = (Complex.Gammaℂ _)⁻¹
  congr 2
  change z + (x.exponent + -y.exponent + ((x.weight + -y.weight).natAbs : ℂ) / 2) = _
  rw [← sub_eq_add_neg x.weight y.weight]
  ring

private theorem compactRestriction_at_one {B : BlockShape n} {ρ : Blocks ℂ B}
    {t : Fin B.length → ℂ} (f : inducedKFinite ρ t) (k : unitaryCompact ℂ n) :
    compactRestriction f k 1 = f.val k.val := by
  change slice B t f.val k.val 1 = _
  rw [slice, PrincipalSeries.inducingCharacter_one, inv_one, one_mul, map_one, one_mul]

private theorem complex_compact_chart_at_one {τ : Equiv.Perm (Fin (singletons n).length)}
    (P : MeromorphicFamily π (permutedBlocks τ π) id (permutedParameter τ))
    (t : Fin n → ℂ) (f : inducedKFinite π t) (k : unitaryCompact ℂ n) :
    P.chartNumerator t (compactRestriction f) k 1 = ((P.num t).val f).val k.val := by
  have h := congrFun (congrFun (P.chart t f) k) 1
  change compactRestriction ((P.num t).val f) k 1 =
    P.chartNumerator t (compactRestriction f) k 1 at h
  rw [compactRestriction_at_one] at h
  exact h.symm

private theorem complex_adjacentIntegral_at_one (hij : j.val = i.val + 1)
    {t : Fin n → ℂ} {μ : AdditiveHaarMeasure ℂ}
    {A : InducedMap π t (permutedBlocks (adjacentPerm i j) π) (permutedParameter (adjacentPerm i j) t)}
    (hA : IsIntertwiningIntegral μ (adjacentPerm i j) π t A) (f : inducedKFinite π t) :
    (A.val f).val 1 = ∫ z, f.val (adjacentSignedChart ℂ i j (by omega) z) ∂μ.measure := by
  let := adjacentSwapCoordinatesUnique hij
  let coord := MeasurableEquiv.funUnique
    (InversionCoordinates (singletons n) (Equiv.swap i j)) ℂ
  have hcoord : MeasurePreserving coord (Measure.pi fun _ => μ.measure) μ.measure :=
    measurePreserving_adjacentSwapCoordinate ℂ hij μ.measure
  have hchart : adjacentSwapIntegrand ℂ i j f.val 1 =
      (fun z => f.val (adjacentSignedChart ℂ i j (by omega) z)) ∘ coord := by
    funext ξ
    simp only [adjacentSwapIntegrand, inv_weyl_mul_inversionRadical_adjacent ℂ hij,
      mul_one, Function.comp_apply]
    rfl
  calc
    (A.val f).val 1 = ∫ x, adjacentSwapIntegrand ℂ i j f.val 1 x ∂(Measure.pi fun _ => μ.measure) := by
      simpa only [adjacentSwapIntegrand, mul_one] using (hA f 1).2.symm
    _ = _ := by
      rw [hchart]
      exact hcoord.integral_comp' (fun z : ℂ => f.val (adjacentSignedChart ℂ i j (by omega) z))

/-- For irreducible admissible tempered `GL₁(ℂ)` blocks and any `a : ℂˣ`, every regular
normalized value for `ψ_a` at the adjacent swap of `i` and `j = i + 1` is nonzero when
`Re(s i - s j) ≥ 0`. -/
def ComplexSingletonAdjacentNonvanishing : Prop :=
  ∀ (a : ℂˣ) (n : ℕ) (π : Blocks ℂ (singletons n)),
    (∀ k, (π k).IsIrreducibleAdmissible ∧ IsTemperedBlock complexParameterSystem (π k)) →
    ∀ (i j : Fin n), j.val = i.val + 1 →
      ∀ (s : Fin n → ℂ), 0 ≤ (s i - s j).re →
        ∀ A : InducedMap π s (permutedBlocks (adjacentPerm i j) π) (permutedParameter (adjacentPerm i j) s),
          IsNormalizedValue complexParameterSystem a (adjacentPerm i j) π s A → A ≠ 0

set_option maxHeartbeats 1300000 in
/-- The radial test has regular normalized value given by a nonzero constant times the
local epsilon factor. The complex Gamma recurrence cancels the radial integral's pole. -/
theorem complexSingletonAdjacentNonvanishing : ComplexSingletonAdjacentNonvanishing := by
  intro a n π hπ i j hij s _ A hA
  obtain ⟨P, ⟨es, U, hes, hU, hPU⟩, hPs, rfl⟩ := hA
  choose d hmem hχ using fun k => exists_complexCharacterData_of_block (π k) (hπ k).1
  let σ := adjacentPerm i j
  let ds (k : Fin n) : List complexParameterSystem.Param := [d k]
  have hds : IsBlockParameters complexParameterSystem π ds := fun k =>
    isComplexLanglandsParameter_singleton_of_mem (π k) (d k) (hmem k)
  obtain ⟨hN, hD⟩ := complex_normalizingFactors_eq (fun k => (hπ k).1) σ a ds es hds hes
  rw [← hN, ← hD] at hPU
  have htemp := (complexBlockParameters_tempered (fun k => (hπ k).1) (fun k => (hπ k).2) hds).2
  have hd (k : Fin n) : (d k).exponent.re = 0 := htemp k (d k) (by simp [ds])
  let b (t : Fin n → ℂ) := t i - t j + (d i).exponent - (d j).exponent +
    (((d i).weight - (d j).weight).natAbs : ℂ) / 2
  let e (t : Fin n → ℂ) : ℂ :=
    complexParameterSystem.pairEpsilon (ds i) ((ds j).map complexParameterSystem.dual) a (t i - t j)
  have he : Differentiable ℂ e := (complexPairEpsilon_differentiable a _ _).comp
    ((differentiable_apply i).sub (differentiable_apply j))
  have hinv : permutationInversions n σ = {(i, j)} := permutationInversions_adjacentSwap hij.symm
  have hcone (t : Fin n → ℂ) {r : ℝ} (ht : r ≤ (t i - t j).re) :
      ∀ ij ∈ permutationInversions n σ, r ≤ (t ij.1 - t ij.2).re := by
    rw [hinv]
    intro ij hij'
    obtain rfl := Finset.mem_singleton.mp hij'
    exact ht
  have hnum_ne (t : Fin n → ℂ) (ht : 0 ≤ (t i - t j).re) :
      normalizingNumerator complexParameterSystem σ ds t ≠ 0 :=
    (complexNormalizingFactors_ne_zero_of_tempered σ ds t htemp).1 (hcone t ht)
  have hnum (t : Fin n → ℂ) :
      normalizingNumerator complexParameterSystem σ ds t = gammaComplex.denominator (b t + 1) := by
    rw [normalizingNumerator, hinv, Finset.prod_singleton]
    change (complexPairLFactor [d i] [(d j).inverse]).denominator (1 + t i - t j) = _
    rw [complex_singleton_pair_denominator]
    congr 1
    unfold b
    ring
  have hden (t : Fin n → ℂ) :
      normalizingDenominator complexParameterSystem σ ds a t = gammaComplex.denominator (b t) * e t := by
    rw [normalizingDenominator, hinv, Finset.prod_singleton]
    change (complexPairLFactor [d i] [(d j).inverse]).denominator (t i - t j) * e t = _
    rw [complex_singleton_pair_denominator]
  let μ := complexParameterSystem.selfDualMeasure a
  let c := Measure.addHaarScalarFactor μ.measure (volume : Measure ℂ)
  have hμ : μ.measure = c • volume := Measure.isAddLeftInvariant_eq_smul _ _
  have hc : (c : ℂ) ≠ 0 := by
    exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ.measure
      (volume : Measure ℂ)).ne'
  obtain ⟨f, α, hα, hflat, hradial⟩ := complexSingletonAdjacentRadialTest n i j hij π d hχ hmem
  obtain ⟨r, hr⟩ := id hU
  let V : Set (Fin n → ℂ) := {t | max r 0 < (t i - t j).re}
  have hV : IsOpen V := isOpen_lt continuous_const
    (Complex.continuous_re.comp ((continuous_apply i).sub (continuous_apply j)))
  have hVne : V.Nonempty := by
    have hji : j ≠ i := by omega
    refine ⟨fun k => if k = i then ((max r 0 + 1 : ℝ) : ℂ) else 0, ?_⟩
    change max r 0 < (((if i = i then ((max r 0 + 1 : ℝ) : ℂ) else 0) : ℂ) -
      (if j = i then ((max r 0 + 1 : ℝ) : ℂ) else 0)).re
    simp [hji]
  let L (t : Fin n → ℂ) := P.chartNumerator t (compactRestriction (f 0)) 1 1
  let R (t : Fin n → ℂ) := P.den t * ((c : ℂ) * α / 2 * e t)
  have hL : Differentiable ℂ L := P.chartNumerator_differentiable _ _ _
  have hR : Differentiable ℂ R := P.den_differentiable.mul (he.const_mul _)
  have hLR : L = R := Langlands.Analysis.eq_of_differentiable_eqOn_open hL hR hV hVne (by
    intro t ht
    have ht₀ : 0 < (t i - t j).re := (le_max_right r 0).trans_lt ht
    have hb : 0 < (b t).re := by
      have hℓ : 0 ≤ ((((d i).weight - (d j).weight).natAbs : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [b, Complex.add_re, Complex.sub_re, hd, add_zero, sub_zero, Complex.div_ofNat_re,
        Complex.natCast_re] at *
      linarith
    have hb_ne : b t ≠ 0 := ne_of_apply_ne Complex.re (by simpa using hb.ne')
    obtain ⟨htU, htI⟩ := hr t (fun ij hij' => by
      change ij ∈ permutationInversions n σ at hij'
      rw [hinv] at hij'
      obtain rfl := Finset.mem_singleton.mp hij'
      exact (le_max_left r 0).trans_lt ht)
    have hrad (z : ℂ) : (f t).val (adjacentSignedChart ℂ i j (by omega) z) =
        α * Complex.exp ((-1 - b t) * (Real.log (1 + ‖z‖ ^ 2) : ℂ)) := by
      rw [hradial]
      congr 3
      unfold b
      ring
    have hβ : (-1 - b t).re < -1 := by simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]; linarith
    have hval : ((U.value t).val (f t)).val 1 = (c : ℂ) * α * ((Real.pi : ℂ) / b t) := by
      calc
        _ = ∫ z, (f t).val (adjacentSignedChart ℂ i j (by omega) z) ∂μ.measure :=
          complex_adjacentIntegral_at_one (A := U.value t) hij htI (f t)
        _ = _ := by
          rw [hμ, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
          simp_rw [hrad]
          rw [integral_const_mul, ComplexSwapJacquet.integral_one_add_norm_sq_cpow hβ,
            show -(-1 - b t + 1) = b t by ring, mul_assoc]
    have hUnum : ((U.num t).val (f t)).val 1 = U.den t * ((U.value t).val (f t)).val 1 := by
      change _ = U.den t * ((U.den t)⁻¹ * ((U.num t).val (f t)).val 1)
      rw [← mul_assoc, mul_inv_cancel₀ htU, one_mul]
    have hT := congrArg (fun A : InducedMap π t (permutedBlocks σ π) (permutedParameter σ t) =>
      (A.val (f t)).val 1) (hPU t)
    change (normalizingNumerator complexParameterSystem σ ds t * U.den t) *
        ((P.num t).val (f t)).val 1 =
      (P.den t * normalizingDenominator complexParameterSystem σ ds a t) *
        ((U.num t).val (f t)).val 1 at hT
    rw [hUnum, hval] at hT
    have hratio : normalizingDenominator complexParameterSystem σ ds a t *
        ((c : ℂ) * α * ((Real.pi : ℂ) / b t)) =
        normalizingNumerator complexParameterSystem σ ds t * ((c : ℂ) * α / 2 * e t) := by
      rw [hden, hnum, gammaComplex_denominator_recurrence (b t)]
      field_simp [hb_ne, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    have hchart : L t = ((P.num t).val (f t)).val 1 := by
      dsimp only [L]
      rw [← hflat t]
      exact complex_compact_chart_at_one P t (f t) 1
    rw [hchart]
    apply mul_left_cancel₀ (mul_ne_zero (hnum_ne t ht₀.le) htU)
    rw [hT]
    calc
      _ = P.den t * U.den t * (normalizingDenominator complexParameterSystem σ ds a t *
          ((c : ℂ) * α * ((Real.pi : ℂ) / b t))) := by ring
      _ = _ := by rw [hratio]; unfold R; ring)
  intro hzero
  have hv := congrArg (fun A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s) =>
    (A.val (f s)).val 1) hzero
  change (P.den s)⁻¹ * ((P.num s).val (f s)).val 1 = 0 at hv
  have hLs : L s = 0 := by
    dsimp only [L]
    rw [← hflat s, complex_compact_chart_at_one]
    exact (mul_eq_zero.mp hv).resolve_left (inv_ne_zero hPs)
  have hRs : R s ≠ 0 := mul_ne_zero hPs <|
    mul_ne_zero (div_ne_zero (mul_ne_zero hc hα) two_ne_zero) (Units.ne_zero _)
  exact hRs ((congrFun hLR s).symm.trans hLs)

end Langlands.NormalizedIntertwining.Archimedean
