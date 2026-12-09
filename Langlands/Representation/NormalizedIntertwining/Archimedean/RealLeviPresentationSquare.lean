import Langlands.Representation.NormalizedIntertwining.Archimedean.RealNormalizedModelTransfer

/-! # The unnormalized quotient square for real Levi refinements -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis
  Langlands.Analysis.SeveralComplex BlockShape Set MeasureTheory

open scoped Manifold ContDiff Matrix.Norms.Operator

open private fine_value_eq_integral
  from Langlands.Representation.NormalizedIntertwining.Archimedean.RealNormalizedModelTransfer

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance 100] LieRing.ofAssociativeRing
private local instance (n : ℕ) : MeasurableSpace (unitaryCompact ℝ n) := borel _
private local instance (n : ℕ) : BorelSpace (unitaryCompact ℝ n) := ⟨rfl⟩

variable {n : ℕ}

private theorem num_apply_eq_den_smul_value {C D : BlockShape n}
    {δ : Blocks ℝ C} {η : Blocks ℝ D} {θ : (Fin C.length → ℂ) → Fin D.length → ℂ}
    (P : MeromorphicFamily δ η id θ) {s : Fin C.length → ℂ} (hs : P.IsRegularAt s)
    (f : inducedKFinite δ s) :
    (P.num s).val f = P.den s • (P.value s).val f := by
  exact (congrArg (fun A : InducedMap δ s η (θ s) => A.val f) (smul_inv_smul₀ hs (P.num s))).symm

/-- The coarse and fine real unnormalized presentations commute with their
Levi quotient maps after clearing denominators. -/
def RealUnnormalizedLeviQuotientSquareStatement : Prop :=
  ∀ {n : ℕ} {B : BlockShape n} {π : Blocks ℝ B} (χ : RealLeviCharacters B) (D : RealLeviDistributions B)
    (σ : Equiv.Perm (Fin B.length)) (μ : AdditiveHaarMeasure ℝ)
    (hQ : IsLeviQuotient B π χ.fineBlocks D.words D.coeff D.measures)
    (hQ' : IsLeviQuotient (permutedShape B σ) (permutedBlocks σ π)
      (permutedBlocks (B := singletons n) (singletonPermutation B σ) χ.fineBlocks : Blocks ℝ (singletons n))
      (D.permute σ).words (D.permute σ).coeff (D.permute σ).measures)
    (P : MeromorphicFamily (B := singletons n) χ.fineBlocks
      (permutedBlocks (B := singletons n) (singletonPermutation B σ) χ.fineBlocks) id
      (permutedParameter (B := singletons n) (singletonPermutation B σ)))
    (U : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
    (_ : IsUnnormalizedPresentation μ (singletonPermutation B σ) χ.fineBlocks P)
    (_ : IsUnnormalizedPresentation μ σ π U)
    (s : Fin B.length → ℂ) (f : inducedKFinite χ.fineBlocks (singletonParameter B s)),
    U.den s • hQ'.toLinearMap (permutedParameter σ s) _
        (permutedParameter_singletonParameter B σ s) ((P.num (singletonParameter B s)).val f) =
      P.den (singletonParameter B s) • (U.num s).val (hQ.toLinearMap s (singletonParameter B s) rfl f)

set_option maxHeartbeats 5500000 in
theorem realUnnormalizedLeviQuotientSquare : RealUnnormalizedLeviQuotientSquareStatement := by
  intro n B π χ D σ μ hQ hQ' P U hP hU s f
  let ρ := singletonPermutation B σ
  let σp := permutedParameter (B := B) σ
  let ρp := permutedParameter (B := singletons n) ρ
  let sp := singletonParameter B
  let sp' := singletonParameter (permutedShape B σ)
  let e (t : Fin B.length → ℂ) : ρp (sp t) = sp' (σp t) :=
    permutedParameter_singletonParameter B σ t
  let χ' (j : Fin n) := χ.fineCharacter (ρ⁻¹ j)
  let hχ' (j : Fin n) := χ.fineCharacter_apply (ρ⁻¹ j)
  let hχ'mem (j : Fin n) := χ.fineCharacter_mem (ρ⁻¹ j)
  let q (t : Fin B.length → ℂ) := hQ.toLinearMap t (sp t) rfl
  let q' (t : Fin B.length → ℂ) := hQ'.toLinearMap (σp t) (ρp (sp t)) (e t)
  let v (t : Fin B.length → ℂ) :=
    borelFlatWeight.shift χ.fineCharacter χ.fineCharacter_apply χ.fineCharacter_mem (sp s) (sp t) f
  have hv : v s = f := FlatWeight.shift_self _ _ _ _ _ f
  have hvc (t : Fin B.length → ℂ) : compactRestriction (q t (v t)) = compactRestriction (q s f) := by
    change compactRestriction (hQ.toLinearMap t (sp t) rfl (v t)) = _
    dsimp only [v]
    rw [hQ.toLinearMap_shift χ.fineCharacter χ.fineCharacter_apply χ.fineCharacter_mem]
    exact hQ.compactRestriction_shift χ.fineCharacter χ.fineCharacter_apply χ.fineCharacter_mem s t (q s f)
  apply compactRestriction_injective (permutedParameter σ s)
  funext k m
  have h0 : (0 : Fin n → ℂ) = sp' (σp 0) := rfl
  let q₀ := hQ'.toLinearMap (σp 0) 0 h0
  let Λ : inducedKFinite (permutedBlocks (B := singletons n) ρ χ.fineBlocks) 0 →ₗ[ℂ] ℂ :=
    (LinearMap.proj m).comp ((LinearMap.proj k).comp (compactRestriction.comp q₀))
  let F (t : Fin B.length → ℂ) := Λ
    (landing χ.fineCharacter χ.fineCharacter_apply χ.fineCharacter_mem χ' hχ' hχ'mem P (sp s) (sp t) f)
  let L (t : Fin B.length → ℂ) := U.den t * F t
  let R (t : Fin B.length → ℂ) := P.den (sp t) * U.chartNumerator t (compactRestriction (q s f)) k m
  have hsp : Differentiable ℂ sp := differentiable_pi.2 fun j => differentiable_apply (B.coordinateBlock j)
  have hF : Differentiable ℂ F :=
    (differentiable_landing χ.fineCharacter χ.fineCharacter_apply χ.fineCharacter_mem χ' hχ' hχ'mem P
      (sp s) Λ f).comp hsp
  have hL : Differentiable ℂ L := U.den_differentiable.mul hF
  have hR : Differentiable ℂ R := (P.den_differentiable.comp hsp).mul
    (U.chartNumerator_differentiable (compactRestriction (q s f)) k m)
  have hF_eval (t : Fin B.length → ℂ) : F t =
      compactRestriction (q' t ((P.num (sp t)).val (v t))) k m := by
    let w := (P.num (sp t)).val (v t)
    have h := hQ'.toLinearMap_shift' χ' hχ' hχ'mem (σp t) (σp 0) (ρp (sp t)) 0 (e t) h0 w
    have hh := congrArg (fun G => compactRestriction G k m) h
    change F t = _
    refine hh.trans ?_
    exact congrFun (congrFun (hQ'.compactRestriction_shift χ' hχ' hχ'mem (σp t) (σp 0) (q' t w)) k) m
  have hR_eval (t : Fin B.length → ℂ) :
      U.chartNumerator t (compactRestriction (q s f)) k m =
        compactRestriction ((U.num t).val (q t (v t))) k m := by
    have h := U.chart t (q t (v t))
    exact (congrArg (fun φ => U.chartNumerator t φ k m) (hvc t)).symm.trans
      (congrFun (congrFun h k) m).symm
  obtain ⟨cP, hcP⟩ := hP
  obtain ⟨cU, hcU⟩ := hU
  obtain ⟨cD, hcD⟩ := χ.exists_integrableLeviMajorants μ σ D.wordLengthBound
  let C := max (max cP cU) cD
  let V : Set (Fin B.length → ℂ) :=
    {t | ∀ ij ∈ permutationInversions B.length σ, C < (t ij.1 - t ij.2).re}
  have hOpen : IsOpen V := isOpen_inversionCone σ C
  obtain ⟨t₀, ht₀⟩ := inversionCone_nonempty σ C
  have he (t : Fin B.length → ℂ) (ht : t ∈ V) : L t = R t := by
    obtain ⟨hPt, hPint⟩ := hcP (sp t) (singletonParameter_cone B σ (fun ij hij =>
      ((le_max_left cP cU).trans (le_max_left _ _)).trans_lt (ht ij hij)))
    obtain ⟨hUt, hUint⟩ := hcU t (fun ij hij =>
      ((le_max_right cP cU).trans (le_max_left _ _)).trans_lt (ht ij hij))
    have hMt := hcD t (fun ij hij => (le_max_right _ _).trans_lt (ht ij hij))
    let w := (P.value (sp t)).val (v t)
    have hw := fine_value_eq_integral χ μ σ t hPint (v t)
    have hvalue : (U.value t).val (q t (v t)) = q' t w :=
      Subtype.ext (D.integral_value_eq χ μ σ π hQ t hUint le_rfl hMt (v t) w.val w.2.1.1 hw)
    change U.den t * F t = P.den (sp t) * U.chartNumerator t (compactRestriction (q s f)) k m
    rw [hF_eval, hR_eval, num_apply_eq_den_smul_value P hPt, num_apply_eq_den_smul_value U hUt,
      hvalue, map_smul, map_smul, map_smul]
    change U.den t * (P.den (sp t) * _) = P.den (sp t) * (U.den t * _)
    exact mul_left_comm _ _ _
  have hz : (fun t => L t - R t) = 0 := eq_zero_of_eventuallyEq_zero (hL.sub hR)
    (Filter.eventually_of_mem (hOpen.mem_nhds ht₀) fun t ht => sub_eq_zero.mpr (he t ht))
  have hs : L s = R s := sub_eq_zero.mp (congrFun hz s)
  change U.den s * F s = P.den (sp s) * U.chartNumerator s (compactRestriction (q s f)) k m at hs
  rw [hF_eval, hR_eval, hv] at hs
  simpa only [map_smul, Pi.smul_apply, smul_eq_mul] using hs

end Langlands.NormalizedIntertwining.Archimedean
