import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjointAnalytic

/-!
# The adjoint property of the archimedean normalized operators from its two inputs

A proof of `AdjointReductionStatement`: the adjoint property of the unnormalized integrals on a
cone and the conjugation of the Rankin–Selberg factors of unitary pairs give the adjoint
property of the normalized operators at every point where both are defined.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Matrix.Norms.Operator
open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false

attribute [local instance 100] LieRing.ofAssociativeRing

variable {F : Type} [RCLike F] {N : ℕ}

/-- A cleared relation `a • num_P(t) = b • num_Q(t)` between two presentations passes to their
numerator charts at any compact restriction. -/
theorem MeromorphicFamily.chartNumerator_smul_of_num_smul {B B' : BlockShape N}
    {π : Blocks F B} {π' : Blocks F B'} {θ' : (Fin B.length → ℂ) → Fin B'.length → ℂ}
    (P Q : MeromorphicFamily π π' id θ') (t : Fin B.length → ℂ) (a b : ℂ)
    (h : a • P.num t = b • Q.num t) {s₀ : Fin B.length → ℂ} (f : inducedKFinite π s₀) :
    a • P.chartNumerator t (compactRestriction f) =
      b • Q.chartNumerator t (compactRestriction f) := by
  let f' : inducedKFinite π (id t) := changeExponents B π s₀ t f
  have hf' : compactRestriction f' = compactRestriction f :=
    compactRestriction_changeExponents B π s₀ t f
  have h' := congrArg (fun A : InducedMap π (id t) π' (θ' t) =>
    compactRestriction ((A : inducedKFinite π (id t) →ₗ[ℂ] inducedKFinite π' (θ' t)) f')) h
  simp only [Submodule.coe_smul, LinearMap.smul_apply, map_smul] at h'
  rw [P.chart, Q.chart, hf'] at h'
  exact h'

/-- The adjoint property of the normalized operators for the archimedean data `S` follows from
the adjoint property of the unnormalized integrals and the conjugation of the pair factors,
when invariant Hermitian forms make blocks unitarizable for `S`. -/
theorem adjointFor_of_inputs [MeasurableSpace F] (S : ParameterSystem F)
    (hunit : ∀ (n : ℕ) (b : Block F n) (h : InvariantPositiveForm b.gkRep),
      (∀ (X : Matrix (Fin n) (Fin n) F) (v w : b.KFinite),
        h.inner (b.gkLie (1 ⊗ₜ X) v) w + h.inner v (b.gkLie (1 ⊗ₜ X) w) = 0) →
      S.IsUnitarizable b)
    (hU : UnnormalizedAdjointFor F) (hP : UnitaryPairFactorConjugationFor F S) :
    AdjointFor F S := by
  intro a N B π hπ h hskew σ H₀ H hH₀ hH
  let : MeasurableSpace (unitaryCompact F N) := borel _
  have : BorelSpace (unitaryCompact F N) := ⟨rfl⟩
  intro μ hμ s A A' hA hA' f g _hsl
  obtain ⟨P, ⟨ds, P₀, hds, ⟨c₀, hP₀⟩, hrel⟩, hPreg, rfl⟩ := hA
  obtain ⟨P', ⟨ds', P₀', hds', ⟨c₀', hP₀'⟩, hrel'⟩, hP'reg, rfl⟩ := hA'
  obtain ⟨cU, hcU⟩ := hU (S.selfDualMeasure a) N B π hπ h hskew σ H₀ H hH₀ hH μ hμ
  choose c _ hc using fun i => Block.exists_centralSign (π i) (hπ i)
  have hun : ∀ i, S.IsUnitarizable (π i) := fun i => hunit _ (π i) (h i) (hskew i)
  have hadm : ∀ i, IsAdmissibleGKModule ((permutedBlocks σ π) i).gkRep := fun i => (hπ _).2
  have hadm' : ∀ i, IsAdmissibleGKModule
      ((permutedBlocks (B := permutedShape B σ) σ⁻¹ (permutedBlocks σ π)) i).gkRep :=
    fun i => (hπ _).2
  -- the four pairings as functions of the parameter
  obtain ⟨X, hX⟩ : ∃ X : (Fin B.length → ℂ) → ℂ, ∀ t, X t =
      ∫ k, H (compactRestriction g k) (P.chartNumerator t (compactRestriction f) k) ∂μ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨X₀, hX₀⟩ : ∃ X₀ : (Fin B.length → ℂ) → ℂ, ∀ t, X₀ t =
      ∫ k, H (compactRestriction g k) (P₀.chartNumerator t (compactRestriction f) k) ∂μ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : (Fin B.length → ℂ) → ℂ, ∀ t, Y t =
      ∫ k, H₀ (reverseChart B σ (P'.chartNumerator (reverseParameter (σ := σ) t)
        (compactRestriction g)) k) (compactRestriction f k) ∂μ :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Y₀, hY₀⟩ : ∃ Y₀ : (Fin B.length → ℂ) → ℂ, ∀ t, Y₀ t =
      ∫ k, H₀ (reverseChart B σ (P₀'.chartNumerator (reverseParameter (σ := σ) t)
        (compactRestriction g)) k) (compactRestriction f k) ∂μ :=
    ⟨_, fun _ => rfl⟩
  have intH : ∀ (z : ℂ) (χ : CompactChart F (permutedShape B σ)),
      ∫ k, H (compactRestriction g k) ((z • χ) k) ∂μ =
        z * ∫ k, H (compactRestriction g k) (χ k) ∂μ := by
    intro z χ
    simp only [Pi.smul_apply, map_smul, smul_eq_mul]
    exact integral_const_mul z _
  have intH₀ : ∀ (z : ℂ) (χ : CompactChart F (permutedShape (permutedShape B σ) σ⁻¹)),
      ∫ k, H₀ (reverseChart B σ (z • χ) k) (compactRestriction f k) ∂μ =
        starRingEnd ℂ z * ∫ k, H₀ (reverseChart B σ χ k) (compactRestriction f k) ∂μ := by
    intro z χ
    simp only [map_smul, Pi.smul_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul]
    exact integral_const_mul _ _
  -- (R1) the normalized and unnormalized pairings for `σ`
  have hR1 : ∀ t, (normalizingNumerator S σ ds t * P₀.den t) * X t =
      (P.den t * normalizingDenominator S σ ds a t) * X₀ t := by
    intro t
    have hch := P.chartNumerator_smul_of_num_smul P₀ t _ _ (hrel t) f
    have := congrArg (fun χ => ∫ k, H (compactRestriction g k) (χ k) ∂μ) hch
    rw [intH, intH] at this
    rw [hX, hX₀]
    exact this
  -- (R2) the normalized and unnormalized pairings for `σ⁻¹`
  have hR2 : ∀ t, starRingEnd ℂ (normalizingNumerator S
        (σ⁻¹ : Equiv.Perm (Fin (permutedShape B σ).length)) ds' (reverseParameter (σ := σ) t) *
        P₀'.den (reverseParameter (σ := σ) t)) * Y t =
      starRingEnd ℂ (P'.den (reverseParameter (σ := σ) t) * normalizingDenominator S
        (σ⁻¹ : Equiv.Perm (Fin (permutedShape B σ).length)) ds' a
        (reverseParameter (σ := σ) t)) * Y₀ t := by
    intro t
    have hch := P'.chartNumerator_smul_of_num_smul P₀' (reverseParameter (σ := σ) t) _ _
      (hrel' (reverseParameter (σ := σ) t)) g
    have := congrArg (fun χ => ∫ k, H₀ (reverseChart B σ χ k) (compactRestriction f k) ∂μ) hch
    rw [intH₀, intH₀] at this
    rw [hY, hY₀]
    exact this
  -- the conjugated normalizing factors
  have htr := fun t => normalizingFactors_reverse_conj S hP a π hπ hun c hc ds hds ds' hds' t
  set ε := ∏ ij ∈ permutationInversions B.length σ, c ij.1 ^ B.size ij.2 * c ij.2 ^ B.size ij.1
    with hε
  -- (R3) the unnormalized adjoint identity on a cone
  set C : ℝ := max c₀ (max c₀' cU) with hC
  have hR3 : ∀ t : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ, C < (t ij.1 - t ij.2).re) →
      P₀.den t ≠ 0 ∧ starRingEnd ℂ (P₀'.den (reverseParameter (σ := σ) t)) ≠ 0 ∧
        starRingEnd ℂ (P₀'.den (reverseParameter (σ := σ) t)) * X₀ t =
          ε * P₀.den t * Y₀ t := by
    intro t ht
    have ht₀ : ∀ ij ∈ permutationInversions B.length σ, c₀ < (t ij.1 - t ij.2).re :=
      fun ij hij => lt_of_le_of_lt (le_max_left _ _) (ht ij hij)
    have ht₀' : ∀ ij ∈ permutationInversions B.length σ, c₀' < (t ij.1 - t ij.2).re :=
      fun ij hij => lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _)) (ht ij hij)
    have htU : ∀ ij ∈ permutationInversions B.length σ, cU < (t ij.1 - t ij.2).re :=
      fun ij hij => lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_right _ _)) (ht ij hij)
    obtain ⟨hreg₀, hint₀⟩ := hP₀ t ht₀
    obtain ⟨hreg₀', hint₀'⟩ := hP₀' (reverseParameter (σ := σ) t) (reverseParameter_cone t c₀' ht₀')
    let ft : inducedKFinite π t := changeExponents B π s t f
    let gt : inducedKFinite (permutedBlocks σ π) (permutedParameter σ fun i => -star (t i)) :=
      changeExponents (permutedShape B σ) (permutedBlocks σ π) _ _ g
    have hft : compactRestriction ft = compactRestriction f :=
      compactRestriction_changeExponents B π s t f
    have hgt : compactRestriction gt = compactRestriction g :=
      compactRestriction_changeExponents _ _ _ _ g
    have key := hcU t htU (P₀.value t) (P₀'.value (reverseParameter (σ := σ) t)) hint₀ hint₀'
      ft gt fun k => ⟨slice_mem_kFiniteLeviProduct ft k, by
        rw [slice_eq_reverseChart (fun i => -star (t i))]
        exact reverseChart_mem_kFiniteLeviProduct π _ k,
        slice_mem_kFiniteLeviProduct _ k, slice_mem_kFiniteLeviProduct gt k⟩
    have h1 : ∀ k : unitaryCompact F N,
        slice (permutedShape B σ) (permutedParameter σ fun i => -star (t i))
          (gt : Langlands.GeneralLinear N F → ℂ) k = compactRestriction g k :=
      fun k => congrFun hgt k
    have h2 : ∀ k : unitaryCompact F N,
        slice (permutedShape B σ) (permutedParameter σ t)
          ((P₀.value t).1 ft : Langlands.GeneralLinear N F → ℂ) k =
          (P₀.den t)⁻¹ • P₀.chartNumerator t (compactRestriction f) k := by
      intro k
      have := congrFun (P₀.compactRestriction_value t ft) k
      rw [← hft]
      exact this
    have h3 : ∀ k : unitaryCompact F N,
        slice B (fun i => -star (t i))
          ((P₀'.value (reverseParameter (σ := σ) t)).1 gt : Langlands.GeneralLinear N F → ℂ) k =
          (P₀'.den (reverseParameter (σ := σ) t))⁻¹ • reverseChart B σ
            (P₀'.chartNumerator (reverseParameter (σ := σ) t) (compactRestriction g)) k := by
      intro k
      rw [slice_eq_reverseChart (fun i => -star (t i)), ← hgt]
      exact (congrArg (fun χ => reverseChart B σ χ k)
        (P₀'.compactRestriction_value (reverseParameter (σ := σ) t) gt)).trans
          (by rw [map_smul]; rfl)
    have h4 : ∀ k : unitaryCompact F N,
        slice B t (ft : Langlands.GeneralLinear N F → ℂ)
          (weylRepresentative F (permutedShape B σ)
              (σ⁻¹ : Equiv.Perm (Fin (permutedShape B σ).length)) *
            weylRepresentative F B σ * (k : Langlands.GeneralLinear N F)) =
          ε • compactRestriction f k := by
      intro k
      rw [slice_weylProduct_mul π σ c hc t _ _ (slice_mem_kFiniteLeviProduct ft k), ← hft]
      rfl
    have eL : ∫ k, H (slice (permutedShape B σ) (permutedParameter σ fun i => -star (t i))
          (gt : Langlands.GeneralLinear N F → ℂ) k)
        (slice (permutedShape B σ) (permutedParameter σ t)
          ((P₀.value t).1 ft : Langlands.GeneralLinear N F → ℂ) k) ∂μ =
        (P₀.den t)⁻¹ * X₀ t := by
      rw [hX₀, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      beta_reduce
      rw [h1, h2, map_smul, smul_eq_mul]
    have eR : ∫ k, H₀ (slice B (fun i => -star (t i))
          ((P₀'.value (reverseParameter (σ := σ) t)).1 gt : Langlands.GeneralLinear N F → ℂ) k)
        (slice B t (ft : Langlands.GeneralLinear N F → ℂ)
          (weylRepresentative F (permutedShape B σ)
              (σ⁻¹ : Equiv.Perm (Fin (permutedShape B σ).length)) *
            weylRepresentative F B σ * (k : Langlands.GeneralLinear N F))) ∂μ =
        (starRingEnd ℂ (P₀'.den (reverseParameter (σ := σ) t)))⁻¹ * (ε * Y₀ t) := by
      rw [hY₀, ← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      beta_reduce
      rw [h3, h4]
      simp only [map_smulₛₗ, LinearMap.smul_apply, RingHom.id_apply, smul_eq_mul, map_inv₀]
      ring
    have key' := eL.symm.trans (key.trans eR)
    have hD₀' : starRingEnd ℂ (P₀'.den (reverseParameter (σ := σ) t)) ≠ 0 :=
      (map_ne_zero _).mpr hreg₀'
    have hD₀ : P₀.den t ≠ 0 := hreg₀
    refine ⟨hD₀, hD₀', ?_⟩
    rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff hD₀ hD₀'] at key'
    linear_combination key'
  -- the difference of the two sides
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (Fin B.length → ℂ) → ℂ, ∀ t, Φ t =
      starRingEnd ℂ (P'.den (reverseParameter (σ := σ) t)) * X t - P.den t * Y t :=
    ⟨_, fun _ => rfl⟩
  have hcone : ∀ t : Fin B.length → ℂ,
      (∀ ij ∈ permutationInversions B.length σ, C < (t ij.1 - t ij.2).re) →
      normalizingNumerator S σ ds t * Φ t = 0 := by
    intro t ht
    obtain ⟨hD₀, hD₀', h3⟩ := hR3 t ht
    have h1 := hR1 t
    have h2 := hR2 t
    obtain ⟨hn, hd⟩ := htr t
    rw [map_mul, map_mul, hn, hd] at h2
    have hmul : P₀.den t * starRingEnd ℂ (P₀'.den (reverseParameter (σ := σ) t)) *
        (normalizingNumerator S σ ds t * Φ t) = 0 := by
      rw [hΦ]
      linear_combination
        (starRingEnd ℂ (P'.den (reverseParameter (σ := σ) t)) *
            starRingEnd ℂ (P₀'.den (reverseParameter (σ := σ) t))) * h1 -
          (P.den t * P₀.den t) * h2 +
          (P.den t * starRingEnd ℂ (P'.den (reverseParameter (σ := σ) t)) *
            normalizingDenominator S σ ds a t) * h3
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero hD₀ hD₀')
  -- the line `ℓ(z) = s + z v`, `v_i = σ i`, through `s`
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℂ → Fin B.length → ℂ, ∀ z i, ℓ z i = s i + z * ((σ i : ℕ) : ℂ) :=
    ⟨_, fun _ _ => rfl⟩
  have hℓeq : ℓ = fun z i => s i + z * ((σ i : ℕ) : ℂ) := funext fun z => funext fun i => hℓ z i
  have hℓd : Differentiable ℂ ℓ := by
    rw [hℓeq]
    fun_prop
  obtain ⟨M, hM⟩ : ∃ M : ℂ → Fin (permutedShape B σ).length → ℂ, ∀ z j,
      M z j = -(starRingEnd ℂ (s (σ⁻¹ j)) + z * ((σ (σ⁻¹ j) : ℕ) : ℂ)) :=
    ⟨_, fun _ _ => rfl⟩
  have hMeq : M = fun z j => -(starRingEnd ℂ (s (σ⁻¹ j)) + z * ((σ (σ⁻¹ j) : ℕ) : ℂ)) :=
    funext fun z => funext fun j => hM z j
  have hMd : Differentiable ℂ M := by
    rw [hMeq]
    fun_prop
  have hθℓ : ∀ z, reverseParameter (σ := σ) (ℓ z) = M (starRingEnd ℂ z) := by
    intro z
    funext j
    simp only [reverseParameter, permutedParameter, hℓ, hM, map_add, map_mul, map_natCast,
      Complex.star_def]
  -- holomorphy of `X`, `Y` and the denominators along the line
  have hintX : ∀ χ ∈ Submodule.span ℂ
      (Set.range fun t => P.chartNumerator t (compactRestriction f)),
      Integrable (fun k => H (compactRestriction g k) (χ k)) μ := by
    intro χ hχ
    induction hχ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, rfl⟩ := hx
      let ft : inducedKFinite π (id t) := changeExponents B π s t f
      have hft : compactRestriction ft = compactRestriction f :=
        compactRestriction_changeExponents B π s t f
      beta_reduce
      rw [← hft, ← P.chart]
      exact integrable_slice_pairing μ H g _
    | zero => simp
    | add x y _ _ hx hy =>
      refine (hx.add hy).congr (Filter.Eventually.of_forall fun k => ?_)
      simp only [Pi.add_apply, map_add]
    | smul z x _ hx => simpa only [Pi.smul_apply, map_smul, smul_eq_mul] using hx.const_mul z
  have hXd : Differentiable ℂ fun z => X (ℓ z) := by
    have := P.differentiable_linearOn_chartNumerator hadm f
      (fun χ => ∫ k, H (compactRestriction g k) (χ k) ∂μ)
      (fun x hx y hy => by
        simp only [Pi.add_apply, map_add]
        exact integral_add (hintX x hx) (hintX y hy))
      (fun z x _ => intH z x) hℓd
    simp only [← hX] at this
    exact this
  let H₀' := H₀.comp (LinearMap.funLeft ℂ ℂ (reverseLevi (F := F) B σ))
  have hintY : ∀ χ ∈ Submodule.span ℂ
      (Set.range fun t' => P'.chartNumerator t' (compactRestriction g)),
      Integrable (fun k => H₀ (reverseChart B σ χ k) (compactRestriction f k)) μ := by
    intro χ hχ
    induction hχ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t', rfl⟩ := hx
      let gt : inducedKFinite (permutedBlocks σ π) (id t') :=
        changeExponents (permutedShape B σ) (permutedBlocks σ π) _ t' g
      have hgt : compactRestriction gt = compactRestriction g :=
        compactRestriction_changeExponents _ _ _ _ g
      beta_reduce
      rw [← hgt, ← P'.chart]
      exact integrable_slice_pairing μ H₀' _ f
    | zero => simp
    | add x y _ _ hx hy =>
      refine (hx.add hy).congr (Filter.Eventually.of_forall fun k => ?_)
      simp only [map_add, Pi.add_apply, LinearMap.add_apply]
    | smul z x _ hx =>
      simpa only [map_smul, Pi.smul_apply, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] using
        hx.const_mul (starRingEnd ℂ z)
  have hYd : Differentiable ℂ fun z => Y (ℓ z) := by
    have h' := P'.differentiable_linearOn_chartNumerator hadm' g
      (fun χ => starRingEnd ℂ (∫ k, H₀ (reverseChart B σ χ k) (compactRestriction f k) ∂μ))
      (fun x hx y hy => by
        simp only [map_add, Pi.add_apply, LinearMap.add_apply]
        rw [integral_add (hintY x hx) (hintY y hy), map_add])
      (fun z x _ => by
        rw [intH₀, map_mul, Complex.conj_conj]) hMd
    have h'' := differentiable_conj_conj h'
    convert h'' using 1
    funext z
    simp only [hY, hθℓ, Complex.conj_conj]
  have hDd : Differentiable ℂ fun z => P.den (ℓ z) := P.den_differentiable.comp hℓd
  have hD'd : Differentiable ℂ fun z => starRingEnd ℂ (P'.den (reverseParameter (σ := σ) (ℓ z))) := by
    have h' := differentiable_conj_conj (P'.den_differentiable.comp hMd)
    convert h' using 1
    funext z
    simp only [hθℓ, Function.comp_apply]
  have hΦd : Differentiable ℂ fun z => Φ (ℓ z) := by
    simp only [hΦ]
    exact (hD'd.mul hXd).sub (hDd.mul hYd)
  -- the cone contains a half-plane of the line
  set R : ℝ := |C| + ∑ ij ∈ permutationInversions B.length σ, ‖s ij.1 - s ij.2‖ + 1 with hR
  have hline : ∀ z : ℂ, R < z.re →
      ∀ ij ∈ permutationInversions B.length σ, C < (ℓ z ij.1 - ℓ z ij.2).re := by
    intro z hz ij hij
    have hσ := ((mem_permutationInversions_iff _ _ _).mp hij).2
    have hδ : (1 : ℝ) ≤ ((σ ij.1 : ℕ) : ℝ) - ((σ ij.2 : ℕ) : ℝ) := by
      have : (σ ij.2 : ℕ) + 1 ≤ (σ ij.1 : ℕ) := hσ
      have : ((σ ij.2 : ℕ) : ℝ) + 1 ≤ ((σ ij.1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hre : (ℓ z ij.1 - ℓ z ij.2).re =
        (s ij.1 - s ij.2).re + z.re * (((σ ij.1 : ℕ) : ℝ) - ((σ ij.2 : ℕ) : ℝ)) := by
      simp only [hℓ, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.natCast_re,
        Complex.natCast_im, mul_zero, sub_zero]
      ring
    have hsum : ‖s ij.1 - s ij.2‖ ≤
        ∑ ij ∈ permutationInversions B.length σ, ‖s ij.1 - s ij.2‖ :=
      Finset.single_le_sum (f := fun ij : Fin B.length × Fin B.length => ‖s ij.1 - s ij.2‖)
        (fun _ _ => norm_nonneg _) hij
    have habs : -‖s ij.1 - s ij.2‖ ≤ (s ij.1 - s ij.2).re :=
      le_trans (neg_le_neg (Complex.abs_re_le_norm _)) (neg_abs_le _)
    have hC1 : C ≤ |C| := le_abs_self C
    have hRpos : 0 < z.re := by
      have : 0 ≤ ∑ ij ∈ permutationInversions B.length σ, ‖s ij.1 - s ij.2‖ :=
        Finset.sum_nonneg fun _ _ => norm_nonneg _
      have : 0 ≤ |C| := abs_nonneg C
      linarith
    rw [hre]
    nlinarith
  -- the identity theorem along the line
  have hzero : Φ (ℓ 0) = 0 := by
    refine eq_zero_of_prod_mul_eq_zero_on (permutationInversions B.length σ)
      (fun ij z => (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).denominator
        (1 + ℓ z ij.1 - ℓ z ij.2)) (fun ij _ => ?_) (fun ij hij => ?_) hΦd
      (isOpen_lt continuous_const Complex.continuous_re) ⟨((R + 1 : ℝ) : ℂ), by simp⟩
      (fun z hz => hcone (ℓ z) (hline z hz)) 0
    · refine (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).entire.comp ?_
      rw [hℓeq]
      fun_prop
    · obtain ⟨z₀, hz₀⟩ := (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).nonzero
      have hσ := ((mem_permutationInversions_iff _ _ _).mp hij).2
      have hb : ((σ ij.1 : ℕ) : ℂ) - ((σ ij.2 : ℕ) : ℂ) ≠ 0 := by
        rw [sub_ne_zero]
        exact_mod_cast (Fin.val_ne_of_ne (ne_of_gt hσ))
      refine ⟨(z₀ - (1 + s ij.1 - s ij.2)) / (((σ ij.1 : ℕ) : ℂ) - ((σ ij.2 : ℕ) : ℂ)), ?_⟩
      have harg : 1 + ℓ ((z₀ - (1 + s ij.1 - s ij.2)) /
            (((σ ij.1 : ℕ) : ℂ) - ((σ ij.2 : ℕ) : ℂ))) ij.1 -
          ℓ ((z₀ - (1 + s ij.1 - s ij.2)) /
            (((σ ij.1 : ℕ) : ℂ) - ((σ ij.2 : ℕ) : ℂ))) ij.2 = z₀ := by
        rw [hℓ, hℓ]
        field_simp
        ring
      simp only [harg]
      exact hz₀
  have hℓ0 : ℓ 0 = s := funext fun i => by simp [hℓ]
  rw [hℓ0, hΦ] at hzero
  -- conclusion at `s`
  have hL : ∀ k : unitaryCompact F N,
      slice (permutedShape B σ) (permutedParameter σ s)
        ((P.value s).1 f : Langlands.GeneralLinear N F → ℂ) k =
        (P.den s)⁻¹ • P.chartNumerator s (compactRestriction f) k :=
    fun k => congrFun (P.compactRestriction_value s f) k
  have hR' : ∀ k : unitaryCompact F N,
      slice B (fun i => -star (s i))
        ((P'.value (permutedParameter σ fun i => -star (s i))).1 g :
          Langlands.GeneralLinear N F → ℂ) k =
        (P'.den (reverseParameter (σ := σ) s))⁻¹ • reverseChart B σ
          (P'.chartNumerator (reverseParameter (σ := σ) s) (compactRestriction g)) k := by
    intro k
    rw [slice_eq_reverseChart (fun i => -star (s i)), P'.compactRestriction_value, map_smul]
    rfl
  have eL : ∫ k, H (compactRestriction g k)
      (slice (permutedShape B σ) (permutedParameter σ s)
        ((P.value s).1 f : Langlands.GeneralLinear N F → ℂ) k) ∂μ = (P.den s)⁻¹ * X s := by
    rw [hX, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    beta_reduce
    rw [hL, map_smul, smul_eq_mul]
  have eR : ∫ k, H₀ (slice B (fun i => -star (s i))
        ((P'.value (permutedParameter σ fun i => -star (s i))).1 g :
          Langlands.GeneralLinear N F → ℂ) k) (compactRestriction f k) ∂μ =
      (starRingEnd ℂ (P'.den (reverseParameter (σ := σ) s)))⁻¹ * Y s := by
    rw [hY, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
    beta_reduce
    rw [hR', map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, map_inv₀]
  have hDs : P.den s ≠ 0 := hPreg
  have hD's : starRingEnd ℂ (P'.den (reverseParameter (σ := σ) s)) ≠ 0 :=
    (map_ne_zero _).mpr hP'reg
  have hfinal : (P.den s)⁻¹ * X s =
      (starRingEnd ℂ (P'.den (reverseParameter (σ := σ) s)))⁻¹ * Y s := by
    rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff hDs hD's]
    linear_combination hzero
  exact eL.trans (hfinal.trans eR.symm)

/-- The adjoint property of the archimedean normalized operators follows from its two
inputs. -/
theorem adjointReduction : AdjointReductionStatement := fun hU hP =>
  ⟨adjointFor_of_inputs realParameterSystem (fun _ _ h hs => ⟨h, hs⟩) hU.1 hP.1,
    adjointFor_of_inputs complexParameterSystem (fun _ _ h hs => ⟨h, hs⟩) hU.2 hP.2⟩

end Langlands.NormalizedIntertwining.Archimedean
