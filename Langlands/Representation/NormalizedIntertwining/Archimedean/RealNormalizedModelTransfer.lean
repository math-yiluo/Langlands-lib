import Langlands.Representation.NormalizedIntertwining.Archimedean.RealLeviIntegralTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompactChartContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedPresentationExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.EntireDensity
import Langlands.Representation.Archimedean.RealPairLFactorRegularityProof

/-! Transfer regular normalized values between isomorphic actual real block realizations. -/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear BlockShape Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open RealLeviDistributions

set_option backward.isDefEq.respectTransparency false

private local instance (n : ℕ) : MeasurableSpace (unitaryCompact ℝ n) := borel _
private local instance (n : ℕ) : BorelSpace (unitaryCompact ℝ n) := ⟨rfl⟩

variable {N : ℕ} {B : BlockShape N}

namespace IsCommonRealLeviQuotient

variable {χ : RealLeviCharacters B} {Q R : RealLeviDistributions B} {π δ : Blocks ℝ B}
    {E : ∀ i, (π i).KFinite ≃ₗ[ℂ] (δ i).KFinite}

private theorem swapQuotients (h : IsCommonRealLeviQuotient χ Q R E) :
    IsCommonRealLeviQuotient χ R Q (fun i => (E i).symm) := by
  have hR (i) (w : BlockPrincipalSeries χ i) : R.onBlock i w.val ∈ (δ i).KFinite := by
    rw [h.comparison]
    exact (E i ⟨_, h.mapsTo i w⟩).2
  refine ⟨hR, ?_, ?_⟩
  · intro i v
    obtain ⟨w, hw⟩ := h.surj i ((E i).symm v)
    refine ⟨w, ?_⟩
    rw [h.comparison, (show (⟨_, h.mapsTo i w⟩ : (π i).KFinite) = (E i).symm v
      from Subtype.ext hw), LinearEquiv.apply_symm_apply]
  · intro i w
    have he : (⟨R.onBlock i w.val, hR i w⟩ : (δ i).KFinite) = E i ⟨_, h.mapsTo i w⟩ :=
      Subtype.ext (h.comparison i w)
    rw [he, LinearEquiv.symm_apply_apply]

private theorem chartTransport_compactRestriction_injective
    (h : IsCommonRealLeviQuotient χ Q R E) (s : Fin B.length → ℂ) :
    Function.Injective (fun f : inducedKFinite π s =>
      chartTransport (fun i => (E i).toLinearMap) (compactRestriction f)) := by
  intro f g hfg
  obtain ⟨x, rfl⟩ := h.left_quotient.toLinearMap_surjective s (singletonParameter B s) rfl f
  obtain ⟨y, rfl⟩ := h.left_quotient.toLinearMap_surjective s (singletonParameter B s) rfl g
  have he : compactRestriction (h.right_quotient.toLinearMap s (singletonParameter B s) rfl x) =
      compactRestriction (h.right_quotient.toLinearMap s (singletonParameter B s) rfl y) := by
    simpa only [h.compactRestriction_toLinearMap] using hfg
  apply compactRestriction_injective s
  exact (h.swapQuotients.compactRestriction_toLinearMap s x).trans
    ((congrArg (chartTransport fun i => (E i).symm.toLinearMap) he).trans
      (h.swapQuotients.compactRestriction_toLinearMap s y).symm)

end IsCommonRealLeviQuotient

private theorem isRealLanglandsParameter_of_equiv {n : ℕ} {π δ : Block ℝ n}
    (E : π.KFinite ≃ₗ[ℂ] δ.KFinite)
    (hK : ∀ k v, E (π.gkRep k v) = δ.gkRep k (E v))
    (hX : ∀ (X : Matrix (Fin n) (Fin n) ℝ) v, E (π.gkLie (1 ⊗ₜ X) v) = δ.gkLie (1 ⊗ₜ X) (E v))
    {ds : List RealBlock} (h : IsRealLanglandsParameter π ds) : IsRealLanglandsParameter δ ds := by
  obtain ⟨hr, ho, hp, A, ha, hA⟩ := h
  refine ⟨hr, ho, hp, E.toLinearMap.comp A, ?_, ?_⟩
  · intro h0
    apply ha
    apply LinearMap.ext
    intro v
    apply E.injective
    have he := LinearMap.congr_fun h0 v
    change E (A v) = 0 at he
    exact he.trans E.map_zero.symm
  · constructor
    · intro k v
      obtain ⟨hv, he⟩ := hA.1 k v
      exact ⟨hv, by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, hK]⟩
    · intro X v
      obtain ⟨hv, he⟩ := hA.2 X v
      exact ⟨hv, by simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, he, hX]⟩

private theorem differentiable_chart_linear {B' : BlockShape N} {π : Blocks ℝ B} {π' : Blocks ℝ B'}
    {θ' : (Fin B.length → ℂ) → Fin B'.length → ℂ} (P : MeromorphicFamily π π' id θ')
    (hadm : ∀ i, IsAdmissibleGKModule (π' i).gkRep) (f : inducedKFinite π 0)
    (Λ : CompactChart ℝ B' →ₗ[ℂ] ℂ) :
    Differentiable ℂ (fun t => Λ (P.chartNumerator t (compactRestriction f))) := by
  obtain ⟨κ, _, k, m, e, -, he⟩ := P.exists_chartNumerator_expansion hadm f
  have h : (fun t => Λ (P.chartNumerator t (compactRestriction f))) = fun t =>
      ∑ j : κ, P.chartNumerator t (compactRestriction f) (k j) (m j) * Λ (e j) := by
    funext t
    conv_lhs => rw [he t]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
  rw [h]
  exact Differentiable.fun_sum fun j _ => (P.chartNumerator_differentiable _ _ _).mul_const _

private theorem compactRestriction_value {B' : BlockShape N} {π : Blocks ℝ B} {π' : Blocks ℝ B'}
    {θ' : (Fin B.length → ℂ) → Fin B'.length → ℂ} (P : MeromorphicFamily π π' id θ')
    (t : Fin B.length → ℂ) (f : inducedKFinite π t) :
    compactRestriction ((P.value t).val f) =
      (P.den t)⁻¹ • P.chartNumerator t (compactRestriction f) := by
  change compactRestriction ((P.den t)⁻¹ • (P.num t).val f) = _
  rw [map_smul, P.chart t f]
  rfl

private theorem fine_value_eq_integral (χ : RealLeviCharacters B) (μ : AdditiveHaarMeasure ℝ)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    {A : InducedMap χ.fineBlocks (singletonParameter B s)
      (permutedBlocks (singletonPermutation B σ) χ.fineBlocks : Blocks ℝ (singletons N))
      (permutedParameter (singletonPermutation B σ) (singletonParameter B s))}
    (hA : IsIntertwiningIntegral μ (singletonPermutation B σ) χ.fineBlocks (singletonParameter B s) A)
    (f : inducedKFinite χ.fineBlocks (singletonParameter B s)) :
    (fun g => ∫ x : InversionCoordinates B σ → ℝ,
      f.val ((weylRepresentative ℝ B σ)⁻¹ * inversionRadical ℝ B σ x * g)
        ∂(Measure.pi fun _ => μ.measure)) = (A.val f).val := by
  funext g
  calc
    _ = ∫ y : InversionCoordinates (singletons N) (singletonPermutation B σ) → ℝ,
        f.val ((weylRepresentative ℝ (singletons N) (singletonPermutation B σ))⁻¹ *
          inversionRadical ℝ (singletons N) (singletonPermutation B σ) y * g)
          ∂(Measure.pi fun _ => μ.measure) := by
      rw [weylRepresentative_singletonPermutation]
      exact (integral_inversionRadical_singletonPermutation B σ ℝ μ.measure
        (fun u => f.val ((weylRepresentative ℝ B σ)⁻¹ * u * g))).symm
    _ = _ := (hA f g).2

/-- Normalized holomorphy is preserved by blockwise `(𝔤, K)` equivalences of real
irreducible admissible inducing blocks, given unnormalized presentation existence. -/
def RealNormalizedHolomorphyTransfer : Prop :=
  ∀ (a : ℝˣ) (N : ℕ) (B : BlockShape N) (π δ : Blocks ℝ B),
    (∀ i, (π i).IsIrreducibleAdmissible) → (∀ i, (δ i).IsIrreducibleAdmissible) →
    ∀ (E : ∀ i, (π i).KFinite ≃ₗ[ℂ] (δ i).KFinite),
      (∀ i k v, E i ((π i).gkRep k v) = (δ i).gkRep k (E i v)) →
      (∀ i (X : Matrix (Fin (B.size i)) (Fin (B.size i)) ℝ) v,
        E i ((π i).gkLie (1 ⊗ₜ X) v) = (δ i).gkLie (1 ⊗ₜ X) (E i v)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      IsNormalizedHolomorphicAt realParameterSystem a σ π s →
        IsNormalizedHolomorphicAt realParameterSystem a σ δ s

/-- Blockwise `(𝔤,K)` equivalences of real inducing models transport regular normalized
values and preserve their injectivity. -/
def RealNormalizedValueTransfer : Prop :=
  ∀ (a : ℝˣ) (N : ℕ) (B : BlockShape N) (π δ : Blocks ℝ B),
    (∀ i, (π i).IsIrreducibleAdmissible) → (∀ i, (δ i).IsIrreducibleAdmissible) →
    ∀ E : ∀ i, (π i).KFinite ≃ₗ[ℂ] (δ i).KFinite,
      (∀ i k v, E i ((π i).gkRep k v) = (δ i).gkRep k (E i v)) →
      (∀ i (X : Matrix (Fin (B.size i)) (Fin (B.size i)) ℝ) v,
        E i ((π i).gkLie (1 ⊗ₜ X) v) = (δ i).gkLie (1 ⊗ₜ X) (E i v)) →
      ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
        {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)},
        IsNormalizedValue realParameterSystem a σ π s A →
        ∃ D : InducedMap δ s (permutedBlocks σ δ) (permutedParameter σ s),
          IsNormalizedValue realParameterSystem a σ δ s D ∧
            (Function.Injective A.1 → Function.Injective D.1)

set_option maxHeartbeats 3000000 in
/-- The two convergent intertwining integrals descend from the same fine integral. Transporting
their compact coefficients gives a regular target value and preserves injectivity. -/
theorem realNormalizedValueTransfer (hex : UnnormalizedPresentationExistenceFor ℝ) :
    RealNormalizedValueTransfer := by
  intro a N B π δ hπ hδ E hEK hEX σ s A hreg
  let S := realParameterSystem
  let μ := S.selfDualMeasure a
  let ρ := singletonPermutation B σ
  let B' := permutedShape B σ
  obtain ⟨P, ⟨ds, U, hds, hU, hP⟩, hPs, rfl⟩ := hreg
  have hds' : IsBlockParameters S δ ds := fun i =>
    isRealLanglandsParameter_of_equiv (E i) (hEK i) (hEX i) (hds i)
  obtain ⟨χ, Q, R, hQ⟩ := exists_commonRealLeviQuotient π δ hπ hδ E hEK hEX
  let hQ' := hQ.permute σ
  let W := chartTransport (B := B') fun i => (E (σ⁻¹ i)).toLinearMap
  let L := max Q.wordLengthBound R.wordLengthBound
  obtain ⟨cM, hcM⟩ := χ.exists_integrableLeviMajorants μ σ L
  obtain ⟨V, hV⟩ := hex μ N B δ hδ σ
  obtain ⟨Z, hZ⟩ := hex μ N (singletons N) χ.fineBlocks χ.fineBlocks_admissible ρ
  obtain ⟨cU, hcU⟩ := id hU
  obtain ⟨cV, hcV⟩ := id hV
  obtain ⟨cZ, hcZ⟩ := id hZ
  let c := max (max cU cV) (max cZ cM)
  let C₀ : Set (Fin B.length → ℂ) := { t | ∀ ij ∈ permutationInversions B.length σ, c < (t ij.1 - t ij.2).re }
  let n₁ := normalizingNumerator S σ ds
  let n₂ := normalizingDenominator S σ ds a
  let C := C₀ ∩ {t | n₁ t ≠ 0}
  have hn₁d : Differentiable ℂ n₁ := normalizingNumerator_differentiable σ ds
  have hn₁ne : ∃ t, n₁ t ≠ 0 := exists_normalizingNumerator_ne_zero (S := S)
    (fun xs ys z h => realPairLFactorRightHalfPlaneRegularity xs ys z h) σ ds
  have hC₀ : IsOpen C₀ := isOpen_inversionCone σ c
  have hC : IsOpen C := hC₀.inter (isOpen_ne_fun hn₁d.continuous continuous_const)
  have hCne : C.Nonempty := (dense_ne_zero_of_differentiable hn₁d hn₁ne).inter_open_nonempty C₀ hC₀
    (inversionCone_nonempty σ c)
  have hUright (t) (ht : t ∈ C) := hcU t (fun ij hij =>
    ((le_max_left cU cV).trans (le_max_left _ _)).trans_lt (ht.1 ij hij))
  have hVright (t) (ht : t ∈ C) := hcV t (fun ij hij =>
    ((le_max_right cU cV).trans (le_max_left _ _)).trans_lt (ht.1 ij hij))
  have hZright (t) (ht : t ∈ C) := hcZ (singletonParameter B t) (singletonParameter_cone B σ (fun ij hij =>
    ((le_max_left cZ cM).trans (le_max_right _ _)).trans_lt (ht.1 ij hij)))
  have hmajorant (t) (ht : t ∈ C) := hcM t (fun ij hij =>
    ((le_max_right cZ cM).trans (le_max_right _ _)).trans_lt (ht.1 ij hij))
  let b (t : Fin B.length → ℂ) := (P.den t * n₂ t) / (n₁ t * V.den t)
  have hb : ∀ t ∈ C, (normalizingNumerator S σ ds t * V.den t) * b t =
      P.den t * normalizingDenominator S σ ds a t := by
    intro t ht
    have hv : V.den t ≠ 0 := (hVright t ht).1
    have hn : n₁ t ≠ 0 := ht.2
    change (n₁ t * V.den t) * ((P.den t * n₂ t) / (n₁ t * V.den t)) = _
    rw [mul_comm, div_mul_cancel₀ _ (mul_ne_zero hn hv)]
  let F₀ := inducedKFinite χ.fineBlocks (singletonParameter B 0)
  let leftAtZero (f : F₀) := hQ.left_quotient.toLinearMap 0 (singletonParameter B 0) rfl f
  let rightAtZero (f : F₀) := hQ.right_quotient.toLinearMap 0 (singletonParameter B 0) rfl f
  let Λ (k : unitaryCompact ℝ N) (m : B'.Levi ℝ) : CompactChart ℝ B' →ₗ[ℂ] ℂ :=
    (LinearMap.proj m).comp ((LinearMap.proj k).comp W)
  let G (f : F₀) (k : unitaryCompact ℝ N) (m : B'.Levi ℝ) (t : Fin B.length → ℂ) :=
    Λ k m (P.chartNumerator t (compactRestriction (leftAtZero f)))
  have hGd (f : F₀) (k : unitaryCompact ℝ N) (m : B'.Levi ℝ) : Differentiable ℂ (G f k m) :=
    differentiable_chart_linear P (fun i => (hπ (σ⁻¹ i)).2) (leftAtZero f) (Λ k m)
  have hG (f₀ : F₀) (k : unitaryCompact ℝ N) (m : B'.Levi ℝ) :
      ∀ t ∈ C, G f₀ k m t = b t * V.chartNumerator t (compactRestriction (rightAtZero f₀)) k m := by
    intro t ht
    let sp := singletonParameter B t
    let tp := permutedParameter σ t
    let z := borelFlatWeight.shift χ.fineCharacter χ.fineCharacter_apply χ.fineCharacter_mem
      (singletonParameter B 0) sp f₀
    let fπ := leftAtZero f₀
    let fδ := rightAtZero f₀
    let Lkm := Λ k m
    let vπ := hQ.left_quotient.toLinearMap t sp rfl z
    let vδ := hQ.right_quotient.toLinearMap t sp rfl z
    have hflatπ : compactRestriction vπ = compactRestriction fπ := by
      dsimp only [vπ, z, sp, fπ, leftAtZero]
      rw [hQ.left_quotient.toLinearMap_shift χ.fineCharacter χ.fineCharacter_apply χ.fineCharacter_mem,
        hQ.left_quotient.compactRestriction_shift]
    have hflatδ : compactRestriction vδ = compactRestriction fδ := by
      dsimp only [vδ, z, sp, fδ, rightAtZero]
      rw [hQ.right_quotient.toLinearMap_shift χ.fineCharacter χ.fineCharacter_apply χ.fineCharacter_mem,
        hQ.right_quotient.compactRestriction_shift]
    let w := ((Z.value sp).val z)
    have hwI := fine_value_eq_integral χ μ σ t (hZright t ht).2 z
    let w' : inducedKFinite (χ.permute σ).fineBlocks (singletonParameter B' tp) := ⟨w.val, by
      rw [← χ.permuted_fineBlocks σ, ← permutedParameter_singletonParameter B σ t]
      exact w.2⟩
    have huval : (U.value t).val vπ =
        hQ'.left_quotient.toLinearMap tp (singletonParameter B' tp) rfl w' :=
      Subtype.ext (Q.integral_value_eq χ μ σ π hQ.left_quotient t (hUright t ht).2
        (le_max_left _ _) (hmajorant t ht) z w.val w.2.1.1 hwI)
    have hvval : (V.value t).val vδ =
        hQ'.right_quotient.toLinearMap tp (singletonParameter B' tp) rfl w' :=
      Subtype.ext (R.integral_value_eq χ μ σ δ hQ.right_quotient t (hVright t ht).2
        (le_max_right _ _) (hmajorant t ht) z w.val w.2.1.1 hwI)
    have hvalues : compactRestriction ((V.value t).val vδ) = W (compactRestriction ((U.value t).val vπ)) := by
      rw [huval, hvval]
      exact hQ'.compactRestriction_toLinearMap tp w'
    rw [compactRestriction_value V, compactRestriction_value U, hflatδ, hflatπ, map_smul] at hvalues
    have hvals := congrArg (fun φ : CompactChart ℝ B' => φ k m) hvalues
    change (V.den t)⁻¹ * V.chartNumerator t (compactRestriction fδ) k m =
      (U.den t)⁻¹ * Lkm (U.chartNumerator t (compactRestriction fπ)) at hvals
    have hnorm := congrArg (fun A : InducedMap π t (permutedBlocks σ π) (permutedParameter σ t) =>
      compactRestriction (A.val vπ)) (hP t)
    change compactRestriction ((n₁ t * U.den t) • (P.num t).val vπ) =
      compactRestriction ((P.den t * n₂ t) • (U.num t).val vπ) at hnorm
    rw [map_smul, map_smul, P.chart t vπ, U.chart t vπ] at hnorm
    change (n₁ t * U.den t) • P.chartNumerator t (compactRestriction (s := t) vπ) =
      (P.den t * n₂ t) • U.chartNumerator t (compactRestriction (s := t) vπ) at hnorm
    rw [hflatπ] at hnorm
    have hn := congrArg Lkm hnorm
    rw [map_smul, map_smul] at hn
    change (n₁ t * U.den t) * G f₀ k m t = (P.den t * n₂ t) * Lkm (U.chartNumerator t (compactRestriction fπ)) at hn
    have hn₀ : n₁ t ≠ 0 := ht.2
    have hu₀ : U.den t ≠ 0 := (hUright t ht).1
    have hv₀ : V.den t ≠ 0 := (hVright t ht).1
    dsimp only [b]
    field_simp [hn₀, hu₀, hv₀] at hvals ⊢
    apply mul_left_cancel₀ hu₀
    linear_combination V.den t * hn - (P.den t * n₂ t) * hvals

  have hcoef : V.HasEntireCompactContinuationOn C b := by
    intro f k m
    obtain ⟨f₀, hf₀⟩ := hQ.right_quotient.toLinearMap_surjective 0 (singletonParameter B 0) rfl f
    refine ⟨G f₀ k m, hGd f₀ k m, ?_⟩
    rw [← hf₀]
    exact hG f₀ k m
  obtain ⟨T, hT, hTden, hTchart⟩ := exists_normalizedPresentation_of_compactChartContinuation
    hds' hV (fun i => (hδ (σ⁻¹ i)).2) (realPairEpsilon_differentiable a) hC hCne
    P.den_differentiable hPs hcoef hb
  refine ⟨T.value s, ⟨T, hT, ?_, rfl⟩, ?_⟩
  · rwa [MeromorphicFamily.IsRegularAt, hTden]
  intro hPinj
  let sp := singletonParameter B s
  let tp := permutedParameter σ s
  let src (z : inducedKFinite χ.fineBlocks sp) := hQ.left_quotient.toLinearMap s sp rfl z
  let dst (z : inducedKFinite χ.fineBlocks sp) := hQ.right_quotient.toLinearMap s sp rfl z
  have hcomm (z : inducedKFinite χ.fineBlocks sp) :
      compactRestriction ((T.value s).val (dst z)) =
        W (compactRestriction ((P.value s).val (src z))) := by
    let z₀ := borelFlatWeight.shift χ.fineCharacter χ.fineCharacter_apply χ.fineCharacter_mem
      sp (singletonParameter B 0) z
    have hπ₀ : compactRestriction (leftAtZero z₀) = compactRestriction (src z) := by
      dsimp only [leftAtZero, z₀, sp, src]
      rw [hQ.left_quotient.toLinearMap_shift χ.fineCharacter χ.fineCharacter_apply χ.fineCharacter_mem,
        hQ.left_quotient.compactRestriction_shift]
    have hδ₀ : compactRestriction (rightAtZero z₀) = compactRestriction (dst z) := by
      dsimp only [rightAtZero, z₀, sp, dst]
      rw [hQ.right_quotient.toLinearMap_shift χ.fineCharacter χ.fineCharacter_apply χ.fineCharacter_mem,
        hQ.right_quotient.compactRestriction_shift]
    rw [compactRestriction_value T, compactRestriction_value P, hTden, map_smul, ← hπ₀, ← hδ₀]
    congr 1
    funext k m
    exact hTchart (rightAtZero z₀) k m (G z₀ k m) (hGd z₀ k m) (hG z₀ k m) s
  intro f g hfg
  obtain ⟨x, rfl⟩ := hQ.right_quotient.toLinearMap_surjective s sp rfl f
  obtain ⟨y, rfl⟩ := hQ.right_quotient.toLinearMap_surjective s sp rfl g
  have he := congrArg (compactRestriction (π := permutedBlocks σ δ) (s := tp)) hfg
  change compactRestriction ((T.value s).val (dst x)) =
    compactRestriction ((T.value s).val (dst y)) at he
  rw [hcomm x, hcomm y] at he
  have heπ : src x = src y :=
    hPinj (hQ'.chartTransport_compactRestriction_injective tp he)
  apply compactRestriction_injective s
  change compactRestriction (dst x) = compactRestriction (dst y)
  exact (hQ.compactRestriction_toLinearMap s x).trans
    ((congrArg (fun f : inducedKFinite π s =>
      chartTransport (fun i => (E i).toLinearMap) (compactRestriction f)) heπ).trans
      (hQ.compactRestriction_toLinearMap s y).symm)

/-- Blockwise equivalence of real inducing models preserves normalized holomorphy. -/
theorem realNormalizedHolomorphyTransfer (hex : UnnormalizedPresentationExistenceFor ℝ) :
    RealNormalizedHolomorphyTransfer := by
  intro a N B π δ hπ hδ E hEK hEX σ s hreg
  obtain ⟨P, hP, hPs⟩ := hreg
  obtain ⟨_, ⟨T, hT, hTs, _⟩, _⟩ :=
    realNormalizedValueTransfer hex a N B π δ hπ hδ E hEK hEX σ s (A := P.value s)
      ⟨P, hP, hPs, rfl⟩
  exact ⟨T, hT, hTs⟩

end Langlands.NormalizedIntertwining.Archimedean
