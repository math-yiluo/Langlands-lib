import Langlands.Representation.NormalizedIntertwining.AdjointInputs
import Langlands.Representation.NormalizedIntertwining.AdjointReductionLemmas
import Langlands.Representation.NormalizedIntertwining.NormalizingFactorConjugation
import Langlands.Representation.NormalizedIntertwining.TitsSign

/-!
# Proof of the reduction of the adjoint property

`adjointReduction` proves `AdjointReductionStatement`: the adjoint property of the
unnormalized integrals and the conjugation of the Rankin–Selberg factors of unitary pairs imply
MW §I.1 (4) for the normalized operators. See the paired Markdown.
-/

noncomputable section

open MeasureTheory Polynomial

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Plancherel

universe uF uV

private theorem cancel_denominator {V : Type*} [AddCommGroup V] [Module ℂ V]
    {a b d : ℂ} {x y : V} (h : (a * d) • x = b • y) (hd : d ≠ 0) :
    a • x = b • (d⁻¹ • y) := by
  calc
    a • x = d⁻¹ • ((a * d) • x) := by rw [smul_smul, mul_comm a d, inv_mul_cancel_left₀ hd]
    _ = b • (d⁻¹ • y) := by rw [h, smul_comm]

private theorem inducedEval_smul {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
    {T : F.TopologicalData} {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, uV} T B}
    {s : Fin B.length → ℂ} (a : ℂ) (v : induced T B π s) (x : GeneralLinear N F.Carrier) :
    inducedEval (a • v) x = a • inducedEval v x := rfl

set_option maxHeartbeats 1500000 in
theorem adjointReduction : AdjointReductionStatement.{uF, uV} := by
  intro hS1 hS2 p _ F ψ ν N B π hπ h σ H hH μ hμ s A A' hA hA' f g
  obtain ⟨P, hP, hPreg, rfl⟩ := hA
  obtain ⟨P', hP', hP'reg, rfl⟩ := hA'
  obtain ⟨L, e, P₀, hLe, hP₀, hrel⟩ := hP
  obtain ⟨L', e', P₀', hLe', hP₀', hrel'⟩ := hP'
  obtain ⟨c₀, hc₀⟩ := hP₀
  obtain ⟨c₀', hc₀'⟩ := hP₀'
  -- central signs of the blocks
  have hsign := fun i => exists_centralSign (T := F.canonicalTopologicalData) (π i) (hπ i) ⟨h i⟩
  choose c hc hcr using hsign
  have hinv : ∀ x : Fin B.length, σ⁻¹ (σ x) = x := fun x => by simp
  -- the inversions of `σ⁻¹`
  have hmem : ∀ ij ∈ permutationInversions B.length σ,
      ((σ ij.2, σ ij.1) : Fin B.length × Fin B.length) ∈
        permutationInversions (permutedShape B σ).length σ⁻¹ := by
    intro ij hij
    simp only [permutationInversions, Finset.mem_filter, Finset.mem_univ, true_and] at hij
    show (σ ij.2, σ ij.1) ∈ Finset.univ.filter
      (fun q : Fin B.length × Fin B.length => q.1 < q.2 ∧ σ⁻¹ q.2 < σ⁻¹ q.1)
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hij.2, by simpa [hinv] using hij.1⟩
  -- the second input: conjugation of the pair factors
  have hLL' : ∀ ij ∈ permutationInversions B.length σ,
      L' (σ ij.2) (σ ij.1) = (L ij.1 ij.2).map (starRingEnd ℂ) := by
    intro ij hij
    have key : ∀ a b : Fin B.length, a = ij.1 → b = ij.2 →
        IsBlockPairLPolynomial.{uF, uV} F ψ ν (π a) (contragredientBlock π b) (L ij.1 ij.2) := by
      rintro a b rfl rfl
      exact (hLe ij hij).1
    exact (hS2 p F ψ ν _ _ (π (σ⁻¹ (σ ij.1))) (π (σ⁻¹ (σ ij.2)))
      ⟨(hπ _).1, (hπ _).2, ⟨h _⟩⟩ ⟨(hπ _).1, (hπ _).2, ⟨h _⟩⟩).1 _ _
      (key _ _ (hinv _) (hinv _)) (hLe' _ (hmem ij hij)).1
  have hee' : ∀ ij ∈ permutationInversions B.length σ,
      (e' (σ ij.2) (σ ij.1)).2 = (e ij.1 ij.2).2 ∧
        ((e' (σ ij.2) (σ ij.1)).1 : ℂ) = (c ij.1 ^ B.size ij.2 * c ij.2 ^ B.size ij.1) *
          starRingEnd ℂ ((e ij.1 ij.2).1 : ℂ) := by
    intro ij hij
    have key : ∀ a b : Fin B.length, a = ij.1 → b = ij.2 →
        IsBlockPairEpsilonFactor.{uF, uV} F ψ ν (π a) (contragredientBlock π b) (e ij.1 ij.2) := by
      rintro a b rfl rfl
      exact (hLe ij hij).2
    have := (hS2 p F ψ ν _ _ (π (σ⁻¹ (σ ij.1))) (π (σ⁻¹ (σ ij.2)))
      ⟨(hπ _).1, (hπ _).2, ⟨h _⟩⟩ ⟨(hπ _).1, (hπ _).2, ⟨h _⟩⟩).2 (c _) (c _) (hc _) (hc _) _ _
      (key _ _ (hinv _) (hinv _)) (hLe' _ (hmem ij hij)).2
    simp only [hinv] at this
    exact this
  -- the parameter `-σt̄` and the normalizing factors of `σ⁻¹` there
  let θ : (Fin B.length → ℂ) → Fin B.length → ℂ := fun t =>
    permutedParameter σ fun i => -star (t i)
  have hnum : ∀ t, normalizingNumerator F.canonicalTopologicalData σ⁻¹ L' (θ t) =
      starRingEnd ℂ (normalizingNumerator F.canonicalTopologicalData σ L t) :=
    fun t => normalizingNumerator_inv_conj _ σ L L' hLL' t
  let sgn : ℂ := ∏ ij ∈ permutationInversions B.length σ,
    c ij.1 ^ B.size ij.2 * c ij.2 ^ B.size ij.1
  have hden : ∀ t, normalizingDenominator F.canonicalTopologicalData σ⁻¹ L' e' (θ t) =
      sgn * starRingEnd ℂ (normalizingDenominator F.canonicalTopologicalData σ L e t) :=
    fun t => normalizingDenominator_inv_conj _ σ L L' e e'
      (fun i j => c i ^ B.size j * c j ^ B.size i) hLL' hee' t
  have hsgn : starRingEnd ℂ sgn = sgn := by
    simp only [sgn, map_prod, map_mul, map_pow, hcr]
  -- the cleared pairings on the compact chart
  obtain ⟨X, hX⟩ : ∃ X : (Fin B.length → ℂ) → ℂ, ∀ t, X t =
      ∫ k, H (inducedEval g (k : GeneralLinear N F.Carrier))
        (P.chartNumerator (parameterPoint F.canonicalTopologicalData t) (compactRestriction f) k)
        ∂μ := ⟨_, fun t => rfl⟩
  have hchart : ∀ t, P.chartNumerator (parameterPoint F.canonicalTopologicalData t)
      (compactRestriction f) = compactRestriction (P.num t (extendParameter f t)) := by
    intro t
    rw [P.chart t (extendParameter f t)]
    exact congrArg _ (compactRestriction_extendParameter f t).symm
  have hXan : AnalyticOnNhd ℂ X Set.univ := by
    obtain ⟨n, b, v, hbv⟩ := P.chartNumerator_polynomial (compactRestriction f)
    let S : Submodule ℂ (CompactChart F.canonicalTopologicalData (permutedShape B σ)
        (permutedBlocks σ π)) :=
      { carrier := {ψ | Integrable (fun k : maximalCompact F.canonicalTopologicalData N =>
          H (inducedEval g (k : GeneralLinear N F.Carrier)) (ψ k)) μ}
        add_mem' := fun {a b} ha hb => by
          show Integrable (fun k : maximalCompact F.canonicalTopologicalData N =>
            H (inducedEval g (k : GeneralLinear N F.Carrier)) ((a + b) k)) μ
          simp only [Pi.add_apply, map_add]
          exact ha.add hb
        zero_mem' := by simp
        smul_mem' := fun a ψ hψ => by
          show Integrable (fun k : maximalCompact F.canonicalTopologicalData N =>
            H (inducedEval g (k : GeneralLinear N F.Carrier)) ((a • ψ) k)) μ
          simp only [Pi.smul_apply, map_smul, smul_eq_mul]
          exact hψ.const_mul a }
    obtain ⟨cX, hcX⟩ := exists_coeff_of_linearOn S
      (fun ψ => ∫ k, H (inducedEval g (k : GeneralLinear N F.Carrier)) (ψ k) ∂μ)
      (fun x hx y hy => by
        simp only [Pi.add_apply, map_add]
        exact integral_add hx hy)
      (fun a x _ => by
        simp only [Pi.smul_apply, map_smul, smul_eq_mul]
        exact integral_const_mul a _) v
    have hXeq : ∀ t, X t = ∑ i, regularEval F.canonicalTopologicalData (b i) t * cX i := by
      intro t
      have hb := hbv ⟨parameterPoint F.canonicalTopologicalData t, Set.mem_univ _⟩
      dsimp only at hb
      have hmemS : (∑ i, (b i).val (parameterPoint F.canonicalTopologicalData t) • v i) ∈ S := by
        rw [← hb, hchart t]
        exact integrable_maximalCompact_pairing (P.num t (extendParameter f t)) g
          (fun x y => H x y) μ hμ
      rw [hX t, show P.chartNumerator (parameterPoint F.canonicalTopologicalData t)
        (compactRestriction f) = _ from hb]
      exact hcX _ hmemS
    rw [show X = fun t => ∑ i, regularEval F.canonicalTopologicalData (b i) t * cX i from
      funext hXeq]
    exact Finset.analyticOnNhd_fun_sum _ fun i _ =>
      (analyticOnNhd_regularEval _ (b i)).mul analyticOnNhd_const
  -- the reindexings of the tensor factors
  let ρ' : BlockTensor F.canonicalTopologicalData (permutedShape (permutedShape B σ) σ⁻¹)
      (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)) ≃ₗ[ℂ]
      BlockTensor F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π) :=
    (PiTensorProduct.reindex ℂ (fun i => (permutedBlocks σ π i : Type (max uF uV)))
      (σ⁻¹ : Equiv.Perm (Fin (permutedShape B σ).length))).symm
  let ρ : BlockTensor F.canonicalTopologicalData B π ≃ₗ[ℂ]
      BlockTensor F.canonicalTopologicalData (permutedShape B σ) (permutedBlocks σ π) :=
    PiTensorProduct.reindex ℂ (fun i => (π i : Type (max uF uV))) σ
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin B.length → ℂ) → ℂ, ∀ t, Y t =
      ∫ k, H (ρ' (P'.chartNumerator (parameterPoint F.canonicalTopologicalData (θ t))
          (compactRestriction g) k))
        (ρ (inducedEval f (k : GeneralLinear N F.Carrier))) ∂μ := ⟨_, fun t => rfl⟩
  have hchart' : ∀ t, P'.chartNumerator (parameterPoint F.canonicalTopologicalData (θ t))
      (compactRestriction g) = compactRestriction (P'.num (θ t) (extendParameter g (θ t))) := by
    intro t
    rw [P'.chart (θ t) (extendParameter g (θ t))]
    exact congrArg _ (compactRestriction_extendParameter g (θ t)).symm
  -- the linear map `t ↦ (-t_{σ⁻¹ i})_i`, whose conjugate is `θ t`
  let ℓ : (Fin B.length → ℂ) →L[ℂ] (Fin B.length → ℂ) :=
    ContinuousLinearMap.pi fun i => -ContinuousLinearMap.proj (σ⁻¹ i)
  have hℓ : ∀ t, θ t = fun i => starRingEnd ℂ (ℓ t i) := by
    intro t
    funext i
    simp [θ, ℓ, permutedParameter]
  have hconjθ : ∀ b : RegularFunction F.canonicalTopologicalData (Fin B.length),
      AnalyticOnNhd ℂ (fun t => starRingEnd ℂ (regularEval F.canonicalTopologicalData b (θ t)))
        Set.univ := by
    intro b
    have h1 := (analyticOnNhd_conj_regularEval_conj F.canonicalTopologicalData b).comp
      (ℓ.analyticOnNhd Set.univ) (Set.mapsTo_univ _ _)
    convert h1 using 2 with t
    simp only [Function.comp_apply, hℓ t]
  have hYan : AnalyticOnNhd ℂ Y Set.univ := by
    obtain ⟨n, b, v, hbv⟩ := P'.chartNumerator_polynomial (compactRestriction g)
    let S : Submodule ℂ (CompactChart F.canonicalTopologicalData
        (permutedShape (permutedShape B σ) σ⁻¹)
        (permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π))) :=
      { carrier := {ψ | Integrable (fun k : maximalCompact F.canonicalTopologicalData N =>
          H (ρ' (ψ k)) (ρ (inducedEval f (k : GeneralLinear N F.Carrier)))) μ}
        add_mem' := fun {a b} ha hb => by
          show Integrable (fun k : maximalCompact F.canonicalTopologicalData N =>
            H (ρ' ((a + b) k)) (ρ (inducedEval f (k : GeneralLinear N F.Carrier)))) μ
          simp only [Pi.add_apply, map_add, LinearMap.add_apply]
          exact ha.add hb
        zero_mem' := by simp
        smul_mem' := fun a ψ hψ => by
          show Integrable (fun k : maximalCompact F.canonicalTopologicalData N =>
            H (ρ' ((a • ψ) k)) (ρ (inducedEval f (k : GeneralLinear N F.Carrier)))) μ
          simp only [Pi.smul_apply, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
            smul_eq_mul]
          exact hψ.const_mul _ }
    obtain ⟨cY, hcY⟩ := exists_coeff_of_linearOn S
      (fun ψ => starRingEnd ℂ (∫ k, H (ρ' (ψ k))
        (ρ (inducedEval f (k : GeneralLinear N F.Carrier))) ∂μ))
      (fun x hx y hy => by
        simp only [Pi.add_apply, map_add, LinearMap.add_apply]
        rw [integral_add hx hy, map_add])
      (fun a x _ => by
        simp only [Pi.smul_apply, map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply,
          smul_eq_mul]
        rw [integral_const_mul, map_mul, Complex.conj_conj]) v
    have hYeq : ∀ t, Y t = ∑ i, starRingEnd ℂ
        (regularEval F.canonicalTopologicalData (b i) (θ t)) * starRingEnd ℂ (cY i) := by
      intro t
      have hb := hbv ⟨parameterPoint F.canonicalTopologicalData (θ t), Set.mem_univ _⟩
      dsimp only at hb
      have hmemS : (∑ i, (b i).val (parameterPoint F.canonicalTopologicalData (θ t)) • v i) ∈
          S := by
        rw [← hb, hchart' t]
        exact integrable_maximalCompact_pairing f (P'.num (θ t) (extendParameter g (θ t)))
          (fun x y => H (ρ' x) (ρ y)) μ hμ
      have h2 := hcY _ hmemS
      rw [← hb] at h2
      rw [hY t, ← Complex.conj_conj (∫ k, _ ∂μ), h2, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul]
      rfl
    rw [show Y = fun t => ∑ i, starRingEnd ℂ
        (regularEval F.canonicalTopologicalData (b i) (θ t)) * starRingEnd ℂ (cY i) from
      funext hYeq]
    exact Finset.analyticOnNhd_fun_sum _ fun i _ => (hconjθ (b i)).mul analyticOnNhd_const
  -- the cleared difference
  obtain ⟨D, hD⟩ : ∃ D : (Fin B.length → ℂ) → ℂ, ∀ t, D t =
      starRingEnd ℂ (P'.denAt (θ t)) * X t - P.denAt t * Y t := ⟨_, fun t => rfl⟩
  have hDan : AnalyticOnNhd ℂ D Set.univ := by
    rw [show D = fun t => starRingEnd ℂ (P'.denAt (θ t)) * X t - P.denAt t * Y t from
      funext hD]
    exact ((hconjθ P'.den).mul hXan).sub
      ((analyticOnNhd_regularEval F.canonicalTopologicalData P.den).mul hYan)
  obtain ⟨C₁, hC₁⟩ := exists_normalizingNumerator_ne_zero F.canonicalTopologicalData σ L
    (fun ij hij => (hLe ij hij).1.eval_zero_ne_zero)
  have hDcone : ∀ t : Fin B.length → ℂ, (∀ ij ∈ permutationInversions B.length σ,
      max (max c₀ c₀') C₁ < (t ij.1 - t ij.2).re) → D t = 0 := by
    intro t ht
    have hc₀t : ∀ ij ∈ permutationInversions B.length σ, c₀ < (t ij.1 - t ij.2).re :=
      fun ij hij => ((le_max_left c₀ c₀').trans (le_max_left _ C₁)).trans_lt (ht ij hij)
    have hc₀'t : ∀ ij ∈ permutationInversions (permutedShape B σ).length σ⁻¹,
        c₀' < ((θ t) ij.1 - (θ t) ij.2).re := by
      intro ij hij
      have h := (mem_permutationInversions_iff _ _ _).mp hij
      have hij' : (σ⁻¹ ij.2, σ⁻¹ ij.1) ∈ permutationInversions B.length σ := by
        apply (mem_permutationInversions_iff _ _ _).mpr
        exact ⟨h.2, (congrArg₂ (· < ·) (σ.apply_symm_apply ij.1) (σ.apply_symm_apply ij.2)).mpr h.1⟩
      have hθ : ((θ t) ij.1 - (θ t) ij.2).re = (t (σ⁻¹ ij.2) - t (σ⁻¹ ij.1)).re := by
        change (-starRingEnd ℂ (t (σ⁻¹ ij.1)) - -starRingEnd ℂ (t (σ⁻¹ ij.2))).re = _
        simp only [Complex.sub_re, Complex.neg_re, Complex.conj_re]
        ring
      rw [hθ]
      exact ((le_max_right c₀ c₀').trans (le_max_left _ C₁)).trans_lt (ht _ hij')
    obtain ⟨hreg, hint⟩ := hc₀ t hc₀t
    obtain ⟨hreg', hint'⟩ := hc₀' (θ t) hc₀'t
    let fₜ := extendParameter f t
    let gₜ := extendParameter g (θ t)
    let K := maximalCompact F.canonicalTopologicalData N
    have hf (k : K) :
        inducedEval fₜ (k : GeneralLinear N F.Carrier) = inducedEval f k :=
      congrFun (compactRestriction_extendParameter f t) k
    have hg (k : K) :
        inducedEval gₜ (k : GeneralLinear N F.Carrier) = inducedEval g k :=
      congrFun (compactRestriction_extendParameter g (θ t)) k
    let X₀ := ∫ k : K, H (inducedEval g (k : GeneralLinear N F.Carrier))
      (inducedEval (P₀.value t fₜ) (k : GeneralLinear N F.Carrier)) ∂μ
    let Y₀ := ∫ k : K, H (ρ' (inducedEval (P₀'.value (θ t) gₜ) (k : GeneralLinear N F.Carrier)))
      (ρ (inducedEval f (k : GeneralLinear N F.Carrier))) ∂μ
    have hpair : X₀ = sgn * Y₀ := by
      let := F.canonicalTopologicalData.topology
      let : MeasurableSpace F.Carrier := borel F.Carrier
      have hpair₀ := hS1 p F N B π h σ H hH μ hμ ν.val.measure ν.val.isAddHaar t
        (P₀.value t) (P₀'.value (θ t)) hint hint' fₜ gₜ
      have htranslate (k : K) :
          H (ρ' (inducedEval (P₀'.value (θ t) gₜ) (k : GeneralLinear N F.Carrier)))
            (ρ (inducedEval fₜ (weylRepresentative (F := F) (permutedShape B σ) σ⁻¹ *
              weylRepresentative B σ * (k : GeneralLinear N F.Carrier)))) =
          sgn * H (ρ' (inducedEval (P₀'.value (θ t) gₜ) (k : GeneralLinear N F.Carrier)))
            (ρ (inducedEval f (k : GeneralLinear N F.Carrier))) := by
        rw [inducedEval_weylProduct_mul σ c hc, hf, map_smul, map_smul, smul_eq_mul]
      change (∫ k : K, H (inducedEval gₜ (k : GeneralLinear N F.Carrier))
          (inducedEval (P₀.value t fₜ) (k : GeneralLinear N F.Carrier)) ∂μ) =
        ∫ k : K, H (ρ' (inducedEval (P₀'.value (θ t) gₜ) (k : GeneralLinear N F.Carrier)))
          (ρ (inducedEval fₜ (weylRepresentative (F := F) (permutedShape B σ) σ⁻¹ *
            weylRepresentative B σ * (k : GeneralLinear N F.Carrier)))) ∂μ at hpair₀
      simp_rw [hg, htranslate] at hpair₀
      rw [integral_const_mul] at hpair₀
      exact hpair₀
    let n := normalizingNumerator F.canonicalTopologicalData σ L t
    let d := normalizingDenominator F.canonicalTopologicalData σ L e t
    let n' := normalizingNumerator F.canonicalTopologicalData σ⁻¹ L' (θ t)
    let d' := normalizingDenominator F.canonicalTopologicalData σ⁻¹ L' e' (θ t)
    have hXt : n * X t = (P.denAt t * d) * X₀ := by
      have hmap : n • P.num t = (P.denAt t * d) • P₀.value t :=
        cancel_denominator (hrel t) hreg
      rw [hX t, hchart t]
      change n * (∫ k : K, H (inducedEval g (k : GeneralLinear N F.Carrier))
        (inducedEval (P.num t fₜ) (k : GeneralLinear N F.Carrier)) ∂μ) = _
      dsimp only [X₀]
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      have he := congrArg (fun v => H (inducedEval g (k : GeneralLinear N F.Carrier))
        (inducedEval v (k : GeneralLinear N F.Carrier))) (DFunLike.congr_fun hmap fₜ)
      simpa only [Representation.IntertwiningMap.smul_apply, inducedEval_smul, map_smul,
        smul_eq_mul] using he
    have hYt : (starRingEnd ℂ n') * Y t = starRingEnd ℂ (P'.denAt (θ t) * d') * Y₀ := by
      have hmap : n' • P'.num (θ t) = (P'.denAt (θ t) * d') • P₀'.value (θ t) :=
        cancel_denominator (hrel' (θ t)) hreg'
      rw [hY t, hchart' t]
      change (starRingEnd ℂ n') * (∫ k : K, H (ρ' (inducedEval (P'.num (θ t) gₜ)
        (k : GeneralLinear N F.Carrier))) (ρ (inducedEval f (k : GeneralLinear N F.Carrier))) ∂μ) = _
      dsimp only [Y₀]
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      have he := congrArg (fun v => H (ρ' (inducedEval v (k : GeneralLinear N F.Carrier)))
        (ρ (inducedEval f (k : GeneralLinear N F.Carrier)))) (DFunLike.congr_fun hmap gₜ)
      simpa only [Representation.IntertwiningMap.smul_apply, inducedEval_smul, map_smul,
        LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] using he
    have hconj_n : starRingEnd ℂ n' = n := by
      change starRingEnd ℂ (normalizingNumerator F.canonicalTopologicalData σ⁻¹ L' (θ t)) = _
      rw [hnum t, Complex.conj_conj]
    have hconj_d : starRingEnd ℂ d' = sgn * d := by
      change starRingEnd ℂ (normalizingDenominator F.canonicalTopologicalData σ⁻¹ L' e' (θ t)) = _
      rw [hden t, map_mul, hsgn, Complex.conj_conj]
    rw [hconj_n, map_mul, hconj_d] at hYt
    have hz : n * D t = 0 := by
      rw [hD t, mul_sub, mul_left_comm n, mul_left_comm n, hXt, hYt, hpair]
      ring
    exact (mul_eq_zero.mp hz).resolve_left
      (hC₁ t (fun ij hij => (le_max_right _ C₁).trans_lt (ht ij hij)))
  have hD0 := eq_zero_of_eq_zero_on_cone σ D hDan _ hDcone s
  rw [hD] at hD0
  -- the two sides at `s`
  have hL : ∀ k : maximalCompact F.canonicalTopologicalData N,
      H (inducedEval g (k : GeneralLinear N F.Carrier))
        (inducedEval (P.value s f) (k : GeneralLinear N F.Carrier)) =
      (P.denAt s)⁻¹ * H (inducedEval g (k : GeneralLinear N F.Carrier))
        (P.chartNumerator (parameterPoint F.canonicalTopologicalData s) (compactRestriction f) k) := by
    intro k
    rw [← P.chart s f]
    change H _ ((P.denAt s)⁻¹ • inducedEval (P.num s f) (k : GeneralLinear N F.Carrier)) = _
    rw [map_smul, smul_eq_mul]
    rfl
  have hR : ∀ k : maximalCompact F.canonicalTopologicalData N,
      H (ρ' (inducedEval (P'.value (θ s) g) (k : GeneralLinear N F.Carrier)))
        (ρ (inducedEval f (k : GeneralLinear N F.Carrier))) =
      starRingEnd ℂ (P'.denAt (θ s))⁻¹ * H (ρ' (P'.chartNumerator
          (parameterPoint F.canonicalTopologicalData (θ s)) (compactRestriction g) k))
        (ρ (inducedEval f (k : GeneralLinear N F.Carrier))) := by
    intro k
    rw [← P'.chart (θ s) g]
    change H (ρ' ((P'.denAt (θ s))⁻¹ • inducedEval (P'.num (θ s) g)
      (k : GeneralLinear N F.Carrier))) _ = _
    rw [map_smul, LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_inv₀]
    rfl
  have hden0 : P.denAt s ≠ 0 := hPreg
  have hden0' : starRingEnd ℂ (P'.denAt (θ s)) ≠ 0 := by
    rw [_root_.map_ne_zero]
    exact hP'reg
  change ∫ k, H (inducedEval g (k : GeneralLinear N F.Carrier))
      (inducedEval (P.value s f) (k : GeneralLinear N F.Carrier)) ∂μ =
    ∫ k, H (ρ' (inducedEval (P'.value (θ s) g) (k : GeneralLinear N F.Carrier)))
      (ρ (inducedEval f (k : GeneralLinear N F.Carrier))) ∂μ
  simp_rw [hL, hR]
  rw [integral_const_mul, integral_const_mul, ← hX s, ← hY s, map_inv₀]
  field_simp
  linear_combination hD0

end Langlands.NormalizedIntertwining
