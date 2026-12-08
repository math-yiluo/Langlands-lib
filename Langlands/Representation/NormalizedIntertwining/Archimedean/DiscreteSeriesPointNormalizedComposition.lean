import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointUnnormalizedComposition
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizePresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedParameters
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramReductionProof

/-!
# Length-additive normalized composition for discrete series

The scalar normalization factors multiply when the inversion lengths
add. Together with the unnormalized composition theorem, this gives the
cleared normalized composition law for discrete series inducing blocks.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] [MeasurableSpace F]

private theorem normalizingFactors_lengthAdditive (S : ParameterSystem F) (a : Fˣ) {l : ℕ}
    (σ τ : Equiv.Perm (Fin l))
    (hlen : permutationInversionCount l (τ * σ) =
      permutationInversionCount l τ + permutationInversionCount l σ)
    (ds : Fin l → List S.Param) (t : Fin l → ℂ) :
    (normalizingNumerator S (τ * σ) ds t =
      normalizingNumerator S σ ds t * normalizingNumerator S τ (fun j => ds (σ⁻¹ j)) (fun j => t (σ⁻¹ j))) ∧
    (normalizingDenominator S (τ * σ) ds a t =
      normalizingDenominator S σ ds a t *
        normalizingDenominator S τ (fun j => ds (σ⁻¹ j)) a (fun j => t (σ⁻¹ j))) := by
  constructor
  · unfold normalizingNumerator
    rw [prod_permutationInversions_mul_of_length_additive τ σ hlen]
    rfl
  · unfold normalizingDenominator
    rw [prod_permutationInversions_mul_of_length_additive τ σ hlen]
    rfl

private theorem normalized_scale_of_cleared {V : Type*} [AddCommGroup V] [Module ℂ V]
    {α β p u : ℂ} {X Y : V} (hα : α ≠ 0) (hu : u ≠ 0)
    (h : (α * u) • X = (p * β) • Y) : X = (p * β * α⁻¹) • (u⁻¹ • Y) := by
  calc
    X = (α * u)⁻¹ • ((α * u) • X) := (inv_smul_smul₀ (mul_ne_zero hα hu) X).symm
    _ = (α * u)⁻¹ • ((p * β) • Y) := congrArg ((α * u)⁻¹ • ·) h
    _ = _ := by
      simp only [smul_smul, mul_inv]
      congr 1
      ring

private theorem openDense_nonzero {l : ℕ} {f : (Fin l → ℂ) → ℂ}
    (hf : Differentiable ℂ f) (hn : ∃ t, f t ≠ 0) : IsOpen {t | f t ≠ 0} ∧ Dense {t | f t ≠ 0} :=
  ⟨isOpen_ne_fun hf.continuous continuous_const, dense_ne_zero_of_differentiable hf hn⟩

private theorem openDense_inter {X : Type*} [TopologicalSpace X] {U V : Set X}
    (hU : IsOpen U ∧ Dense U) (hV : IsOpen V ∧ Dense V) : IsOpen (U ∩ V) ∧ Dense (U ∩ V) :=
  ⟨hU.1.inter hV.1, hU.2.inter_of_isOpen_left hV.2 hU.1⟩

variable [BorelSpace F]

set_option maxHeartbeats 2600000 in
/-- The normalized length-additive composition identity for irreducible
admissible discrete series inducing blocks. -/
def LengthAdditiveDiscreteSeriesCocycleFor (F : Type) [RCLike F] [MeasurableSpace F] [BorelSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ t : ℝ, IsDiscreteSeriesBlock S (π i) t) →
    ∀ (σ τ : Equiv.Perm (Fin B.length)),
      permutationInversionCount B.length (τ * σ) =
        permutationInversionCount B.length τ + permutationInversionCount B.length σ →
      ∀ (P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ))
        (Q : MeromorphicFamily (permutedBlocks σ π)
          (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
          (permutedParameter (B := permutedShape B σ) τ))
        (R : MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ))),
        IsNormalizedPresentation (B := B) S a σ π P →
        IsNormalizedPresentation (B := permutedShape B σ) S a τ (permutedBlocks σ π) Q →
        IsNormalizedPresentation (B := B) S a (τ * σ) π R →
        ∀ t, R.den t • (Q.num (permutedParameter σ t)).val.comp (P.num t).val =
          (P.den t * Q.den (permutedParameter σ t)) • (R.num t).val

set_option maxHeartbeats 6400000 in
private theorem lengthAdditiveDiscreteSeriesCocycleFor_of_singletons (S : ParameterSystem F)
    (hI : InducedDeepConeIntegrabilityFor F)
    (hSing : ∀ {d : ℕ} (b : Block F d), b.IsIrreducibleAdmissible →
      (∃ t : ℝ, IsDiscreteSeriesBlock S b t) →
      ∃ δ : S.Param, S.exponentRe δ = 0 ∧ ∀ es, S.IsParameter b es → es = [δ])
    (hNum : ∀ {l : ℕ} (w : Equiv.Perm (Fin l)) (es : Fin l → List S.Param) (t : Fin l → ℂ),
      (∀ j δ, δ ∈ es j → S.exponentRe δ = 0) →
      (∀ ij ∈ permutationInversions l w, 0 ≤ (t ij.1 - t ij.2).re) →
      normalizingNumerator S w es t ≠ 0) : LengthAdditiveDiscreteSeriesCocycleFor F S := by
  intro a N B π hπ σ τ hlen P Q R hP hQ hR t
  obtain ⟨dP, P₀, hParP, hP₀, hNormP⟩ := hP
  obtain ⟨dQ, Q₀, hParQ, hQ₀, hNormQ⟩ := hQ
  obtain ⟨dR, R₀, hParR, hR₀, hNormR⟩ := hR
  let θ := permutedParameter (B := B) σ
  let hadm (i : Fin (permutedShape B σ).length) := (hπ (σ⁻¹ i)).1.2
  choose δ hZero hList using fun i => hSing (π i) (hπ i).1 (hπ i).2
  let ds (i : Fin B.length) := [δ i]
  let ds' (i : Fin (permutedShape B σ).length) := ds (σ⁻¹ i)
  rw [show dP = ds from funext fun i => hList i (dP i) (hParP i)] at hNormP
  rw [show dR = ds from funext fun i => hList i (dR i) (hParR i)] at hNormR
  rw [show dQ = ds' from funext fun i => hList (σ⁻¹ i) (dQ i) (hParQ i)] at hNormQ
  have hθ : Differentiable ℂ θ := differentiable_pi.2 fun j => differentiable_apply (σ.symm j)
  have hθsurj : Function.Surjective θ := fun y =>
    ⟨fun j => y (σ j), funext fun j => congrArg y (σ.apply_symm_apply j)⟩
  have hPre (d : (Fin B.length → ℂ) → ℂ) (hd : Differentiable ℂ d) (hne : ∃ t, d t ≠ 0) :
      IsOpen {t | d (θ t) ≠ 0} ∧ Dense {t | d (θ t) ≠ 0} := by
    obtain ⟨t, ht⟩ := hne
    obtain ⟨u, rfl⟩ := hθsurj t
    exact openDense_nonzero (hd.comp hθ) ⟨u, ht⟩
  have hBase := openDense_inter (openDense_nonzero P.den_differentiable P.den_ne_zero)
    (hPre Q.den Q.den_differentiable Q.den_ne_zero)
  obtain ⟨s₀, hPs, hQs⟩ := hBase.2.nonempty
  let C := P.compPermuted Q hadm (s := s₀) hPs hQs
  obtain ⟨u₀, huP, huQ, hUnnormalized⟩ :=
    exists_compPermuted_isUnnormalizedPresentation hI (fun i => (hπ i).1) hlen hP₀ hQ₀
  have hU (s : Fin B.length → ℂ) :
      R₀.den s • (Q₀.num (θ s)).val.comp (P₀.num s).val =
        (P₀.den s * Q₀.den (θ s)) • (R₀.num s).val :=
    congrArg Subtype.val (unnormalizedPresentations_cleared_eq hUnnormalized hR₀ s)
  let α := normalizingNumerator S (τ * σ) ds
  have hα : ∃ s, α s ≠ 0 := by
    refine ⟨fun i => ((-(i.val : ℝ)) : ℂ), hNum (τ * σ) ds _ (fun j p hp => ?_) (fun ij hij => ?_)⟩
    · obtain rfl := List.mem_singleton.mp hp
      exact hZero j
    · have hlt : ij.1 < ij.2 := ((mem_permutationInversions_iff _ _ _).mp hij).1
      have h : (ij.1.val : ℝ) ≤ (ij.2.val : ℝ) := by exact_mod_cast hlt.le
      rw [Complex.sub_re]
      exact sub_nonneg.mpr (neg_le_neg h)
  have hαdiff := normalizingNumerator_differentiable (τ * σ) ds
  have hUreg := openDense_inter (openDense_inter
    (openDense_nonzero P₀.den_differentiable P₀.den_ne_zero)
    (hPre Q₀.den Q₀.den_differentiable Q₀.den_ne_zero))
    (openDense_inter (openDense_nonzero R₀.den_differentiable R₀.den_ne_zero)
      (openDense_nonzero hαdiff hα))
  have hEq : R.den t • C.num t = C.den t • R.num t := by
    refine C.weighted_num_eq_of_nonempty_open R R.den_differentiable C.den_differentiable
      hUreg.1 hUreg.2.nonempty (fun s hs => ?_) t
    have hPreg : P₀.IsRegularAt s := hs.1.1
    have hQreg : Q₀.IsRegularAt (θ s) := hs.1.2
    have hRreg : R₀.IsRegularAt s := hs.2.1
    have hnR : α s ≠ 0 := hs.2.2
    have hFactors := normalizingFactors_lengthAdditive S a σ τ hlen ds s
    have hnProd : normalizingNumerator S σ ds s * normalizingNumerator S τ ds' (θ s) ≠ 0 := by
      exact fun he => hnR (hFactors.1.trans he)
    have hnP := left_ne_zero_of_mul hnProd
    have hnQ := right_ne_zero_of_mul hnProd
    have hp₀ : (normalizingNumerator S σ ds s * P₀.den s) • (P.num s).val =
        (P.den s * normalizingDenominator S σ ds a s) • (P₀.num s).val :=
      congrArg Subtype.val (hNormP s)
    have hq₀ : (normalizingNumerator S τ ds' (θ s) * Q₀.den (θ s)) • (Q.num (θ s)).val =
        (Q.den (θ s) * normalizingDenominator S τ ds' a (θ s)) • (Q₀.num (θ s)).val :=
      congrArg Subtype.val (hNormQ (θ s))
    have hr₀ : (α s * R₀.den s) • (R.num s).val =
        (R.den s * normalizingDenominator S (τ * σ) ds a s) • (R₀.num s).val :=
      congrArg Subtype.val (hNormR s)
    have hp := normalized_scale_of_cleared (X := (P.num s).val) (Y := (P₀.num s).val) hnP hPreg hp₀
    have hq := normalized_scale_of_cleared (X := (Q.num (θ s)).val) (Y := (Q₀.num (θ s)).val) hnQ hQreg hq₀
    have hr := normalized_scale_of_cleared (X := (R.num s).val) (Y := (R₀.num s).val) hnR hRreg hr₀
    have hM : (Q₀.value (θ s)).val.comp (P₀.value s).val = (R₀.value s).val := by
      change ((Q₀.den (θ s))⁻¹ • (Q₀.num (θ s)).val).comp
        ((P₀.den s)⁻¹ • (P₀.num s).val) = (R₀.den s)⁻¹ • (R₀.num s).val
      rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul]
      exact smul_eq_of_cocycle hRreg hPreg hQreg (hU s)
    apply Subtype.ext
    change R.den s • (Q.num (θ s)).val.comp (P.num s).val =
      (P.den s * Q.den (θ s)) • (R.num s).val
    rw [hp, hq, hr]
    change R.den s •
      ((Q.den (θ s) * normalizingDenominator S τ ds' a (θ s) *
        (normalizingNumerator S τ ds' (θ s))⁻¹) • (Q₀.value (θ s)).val).comp
      ((P.den s * normalizingDenominator S σ ds a s *
        (normalizingNumerator S σ ds s)⁻¹) • (P₀.value s).val) =
        (P.den s * Q.den (θ s)) •
          ((R.den s * normalizingDenominator S (τ * σ) ds a s * (α s)⁻¹) • (R₀.value s).val)
    have heN : α s = normalizingNumerator S σ ds s * normalizingNumerator S τ ds' (θ s) := hFactors.1
    have heD : normalizingDenominator S (τ * σ) ds a s =
      normalizingDenominator S σ ds a s * normalizingDenominator S τ ds' a (θ s) := hFactors.2
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hM, heD, heN]
    simp only [smul_smul, mul_inv]
    congr 1
    ring
  exact congrArg Subtype.val hEq

/-- Length-additive composition for normalized discrete series intertwiners
over the real and complex fields. -/
def LengthAdditiveDiscreteSeriesCocycleStatement : Prop :=
  LengthAdditiveDiscreteSeriesCocycleFor ℝ realParameterSystem ∧
    LengthAdditiveDiscreteSeriesCocycleFor ℂ complexParameterSystem

theorem lengthAdditiveDiscreteSeriesCocycle : LengthAdditiveDiscreteSeriesCocycleStatement := by
  constructor
  · refine lengthAdditiveDiscreteSeriesCocycleFor_of_singletons realParameterSystem inducedDeepConeIntegrability.1 ?_
      (fun w es t h => (realNormalizingFactors_ne_zero_of_tempered w es t h).1)
    intro d b hb h
    obtain ⟨_, δ, hδ, hUnitary, _⟩ := h
    refine ⟨δ, hUnitary.1, fun es he => List.perm_singleton.mp
      (realLanglandsParameter_perm_of_tempered hb hδ he (fun x hx => ?_)).symm⟩
    obtain rfl := List.mem_singleton.mp hx
    exact hUnitary.1
  · refine lengthAdditiveDiscreteSeriesCocycleFor_of_singletons complexParameterSystem inducedDeepConeIntegrability.2 ?_
      (fun w es t h => (complexNormalizingFactors_ne_zero_of_tempered w es t h).1)
    intro d b hb h
    obtain ⟨_, δ, hδ, hUnitary, _⟩ := h
    exact ⟨δ, hUnitary, fun es he => List.perm_singleton.mp (complexLanglandsParameter_perm hb he hδ)⟩

end Langlands.NormalizedIntertwining.Archimedean
