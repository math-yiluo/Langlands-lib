import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexPrincipalSeriesBanachExtensionStatement
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealPrincipalSeriesBanachExtension
import Langlands.Representation.Archimedean.ComplexSmoothCompactFiniteDensity
import Langlands.Global.RankinSelberg.ComplexPrincipalSeriesWordBound
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # The Banach extension property of complex principal series -/

noncomputable section

open Filter Set
open scoped Matrix.Norms.Operator Topology TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal
open DerivativeSmoothVectors ComplexCompactDirac

universe uE uF

variable {n : ℕ}

local notation "G" n:max => Langlands.GeneralLinear n ℂ
local notation "M" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "I" n:max => matrixModel ℂ n
local notation "V" n:max ds:max => Automorphic.complexStandardKFinite n ds
local notation "D" n:max R:max => DerivativeSmoothVectors (I n) R
local notation:max "R₀" n:max ds:max => ComplexStandardCompactBanach.representation (n := n) ds
local notation:max "ε" n:max R:max => derivativeCLM (I n) R []

private theorem complexUnits_preconnected (n : ℕ) : PreconnectedSpace (G n) := by
  have hOpen : Topology.IsOpenEmbedding (Units.val : G n → M n) :=
    Units.isOpenEmbedding_val
  have hVal := hOpen.isEmbedding.isInducing
  have hRange : Set.range (Units.val : G n → M n) = {X : M n | IsUnit X} := rfl
  refine ⟨hVal.isPreconnected_image.mp ?_⟩
  rw [image_univ, hRange]
  exact isPreconnected_complexMatrixUnits n

private theorem map_representation_complex_of_lie
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (R : G n →* (E →L[ℂ] E)) (S : G n →* (F →L[ℂ] F))
    (hR : IsContinuousRepresentation R) (hS : IsContinuousRepresentation S)
    (T : D n R →L[ℂ] D n S)
    (hLie : ∀ X v, T (operator (I n) R X v) = operator (I n) S X (T v))
    (g : G n) (v : D n R) :
    T (representation (I n) R g v) = representation (I n) S g (T v) := by
  let ρ := representation (I n) R
  let σ := representation (I n) S
  let H : Subgroup (G n) :=
    { carrier := {a | ∀ w : D n R, T (ρ a w) = σ a (T w)}
      one_mem' := by
        change ∀ w : D n R, T (ρ 1 w) = σ 1 (T w)
        simp only [map_one, Module.End.one_apply, implies_true]
      mul_mem' := by
        intro a b ha hb w
        change ∀ w, T (ρ a w) = σ a (T w) at ha
        change ∀ w, T (ρ b w) = σ b (T w) at hb
        simp only [map_mul, Module.End.mul_apply, ha, hb]
      inv_mem' := by
        intro a ha w
        have h := congrArg (σ a⁻¹) (ha (ρ a⁻¹ w))
        simpa only [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, inv_mul_cancel,
          map_one, Module.End.one_apply] using h.symm }
  have hexp (X : M n) : NormedSpace.exp X ∈ Units.val '' (H : Set (G n)) := by
    let γ (t : ℝ) : G n := (NormedSpace.isUnit_exp (t • X)).unit
    have hval (t : ℝ) : (γ t).val = NormedSpace.exp (t • X) := IsUnit.unit_spec _
    have h₀ : γ 0 = 1 := Units.ext (by rw [hval, zero_smul, NormedSpace.exp_zero, Units.val_one])
    have hdiff : Differentiable ℝ (fun t => (γ t).val) := by
      simp_rw [hval]
      exact fun t => (hasDerivAt_exp_smul_const X t).differentiableAt
    refine ⟨γ 1, ?_, by rw [hval, one_smul]⟩
    intro w
    exact map_representation_of_differentiable_path R S hR hS T hLie γ h₀ hdiff 1 w
  have hmap : Filter.map (NormedSpace.exp : M n → M n) (𝓝 0) = 𝓝 (1 : M n) := by
    have h : HasStrictFDerivAt NormedSpace.exp
        ((ContinuousLinearEquiv.refl ℝ (M n)) : M n →L[ℝ] M n) 0 :=
      hasStrictFDerivAt_exp_zero
    simpa only [NormedSpace.exp_zero] using h.map_nhds_eq_of_equiv
  have hnear : Units.val '' (H : Set (G n)) ∈ 𝓝 (1 : M n) := by
    rw [← hmap]
    change ∀ᶠ X in 𝓝 (0 : M n), NormedSpace.exp X ∈ Units.val '' (H : Set (G n))
    exact Filter.Eventually.of_forall hexp
  have hH : (H : Set (G n)) ∈ 𝓝 (1 : G n) := by
    refine Filter.mem_of_superset ((Units.continuous_val.tendsto (1 : G n)) hnear) ?_
    rintro a ⟨b, hb, hab⟩
    exact Units.val_injective hab ▸ hb
  let O : OpenSubgroup (G n) := ⟨H, H.isOpen_of_mem_nhds hH⟩
  let : PreconnectedSpace (G n) := complexUnits_preconnected n
  have hAll : (O : Set (G n)) = univ := IsClopen.eq_univ ⟨O.isClosed, O.isOpen⟩ ⟨1, O.one_mem⟩
  have hg : g ∈ (O : Set (G n)) := hAll.symm ▸ mem_univ g
  exact (show g ∈ H from hg) v

private theorem iteratedLieDerivative_embed_complex (ds : List ComplexCharacterData) :
    ∀ (Xs : List (M n)) (f : complexStandardModule n ds), ∃ f' : complexStandardModule n ds,
      (f' : G n → ℂ) = iteratedRightDerivative ℂ Xs (f : G n → ℂ) ∧
      iteratedLieDerivative (I n) (R₀ n ds) Xs (ComplexStandardCompactBanach.embed ds f) =
        ComplexStandardCompactBanach.embed ds f'
  | [], f => ⟨f, rfl, rfl⟩
  | X :: Xs, f => by
    obtain ⟨f', hf', h⟩ := iteratedLieDerivative_embed_complex ds Xs f
    refine ⟨ComplexStandardCompactBanach.differentiate ds X f', ?_, ?_⟩
    · rw [ComplexStandardCompactBanach.differentiate_val, hf']
      rfl
    · change lieDerivative (I n) (R₀ n ds) X (iteratedLieDerivative (I n) (R₀ n ds) Xs _) = _
      rw [h, ComplexStandardCompactBanach.lieDerivative_embed]

private theorem norm_embed_le_complex (ds : List ComplexCharacterData)
    (f : complexStandardModule n ds) {B : ℝ}
    (hB : ∀ k ∈ unitaryCompact ℂ n, ‖(f : G n → ℂ) k‖ ≤ B) :
    ‖ComplexStandardCompactBanach.embed ds f‖ ≤ B := by
  change ‖ComplexStandardCompactBanach.compactRestriction ds f‖ ≤ B
  rw [ContinuousMap.norm_le_of_nonempty]
  intro k
  rw [ComplexStandardCompactBanach.compactRestriction_apply]
  exact hB _ k.2

private theorem derivativeCLM_nil_representation_complex
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (R : G n →* (E →L[ℂ] E)) (g : G n) (y : D n R) :
    ε n R (representation (I n) R g y) = R g (ε n R y) := by
  simp only [derivativeCLM_apply, iteratedLieDerivative_nil, toSmooth_representation,
    smoothRepresentation_apply]

set_option maxHeartbeats 1000000 in
private theorem principalSeriesBanachExtension_of_pos (hn : 0 < n) (ds : List ComplexCharacterData) :
    PrincipalSeriesBanachExtension.{uE} ℂ n (complexPositionCharacter ds) := by
  intro E _ _ _ R hR f hf
  let R₁ := R₀ n ds
  have hR₁ : IsContinuousRepresentation R₁ := ComplexStandardCompactBanach.isContinuousRepresentation ds
  let F := smoothKFinite ℂ n R₁
  let e := ComplexStandardCompactBanach.compactFiniteEquiv (n := n) ds
  let j := compactSmoothInclusion (n := n) ds
  have he : IsSmoothGKIntertwiner ℂ n R₁ (complexStandardRep n ds) (complexStandardLie n ds) j :=
    ComplexStandardCompactBanach.isSmoothGKIntertwiner_compactFiniteEquiv ds
  obtain ⟨S, C, hC, hb⟩ := complexPrincipalSeriesWordBound n hn ds E R f hR hf
  let t : F →ₗ[ℂ] D n R := f.comp e.symm.toLinearMap
  have ht (v : V n ds) : t (e v) = f v := congrArg f (e.symm_apply_apply v)
  have htc : Continuous t := by
    apply (isEmbedding_derivativeCoordinates (I n) R).isInducing.continuous_iff.mpr
    apply continuous_pi
    intro Xs
    let l := (derivativeCLM (I n) R Xs).toLinearMap.comp t
    change Continuous l
    apply continuous_of_tendsto_nhds_zero l
    let q (x : F) := C * ∑ Ys ∈ S, ‖derivativeCLM (I n) R₁ (Ys ++ Xs) x.val‖
    have hq : Continuous q := continuous_const.mul (continuous_finsetSum S fun Ys _ =>
      ((derivativeCLM (I n) R₁ (Ys ++ Xs)).continuous.comp continuous_subtype_val).norm)
    have hq₀ : q 0 = 0 := by
      simp only [q, ZeroMemClass.coe_zero, map_zero, norm_zero, Finset.sum_const_zero, mul_zero]
    refine squeeze_zero_norm (fun x => ?_) (hq₀ ▸ hq.continuousAt.tendsto)
    obtain ⟨v, rfl⟩ := e.surjective x
    change ‖derivativeCLM (I n) R Xs (t (e v))‖ ≤ q (e v)
    let w := Xs.foldr (fun X y => standardDirection ds X y) v
    have hword : ε n R (f w) = derivativeCLM (I n) R Xs (f v) :=
      derivativeCLM_standardWord R f hf Xs [] v
    rw [ht, ← hword]
    exact (hb w).trans_eq (by
      change C * ∑ Ys ∈ S, ‖derivativeCLM (I n) R₁ Ys (j w)‖ = _
      dsimp only [q]
      apply congrArg (C * ·)
      exact Finset.sum_congr rfl fun Ys _ => congrArg norm (derivativeCLM_standardWord R₁ j he Xs Ys v))
  let t₀ : F →L[ℂ] D n R := ⟨t, htc⟩
  let ι : F →L[ℂ] D n R₁ := ⟨F.subtype, continuous_subtype_val⟩
  let : CompleteSpace (D n R) := completeSpace_of_isContinuousRepresentation_units R hR
  let : IsUniformAddGroup F := F.toAddSubgroup.isUniformAddGroup
  have hι : DenseRange ι := by
    change Dense (Set.range (Subtype.val : F → D n R₁))
    rw [Subtype.range_coe]
    exact complexSmoothCompactFiniteDensity n _ R₁ hR₁
  let T := t₀.extend ι
  have hT (v : V n ds) : T (j v) = f v :=
    (t₀.extend_eq hι isUniformEmbedding_subtype_val.isUniformInducing (e v)).trans (ht v)
  have hLie (X : M n) (x : D n R₁) :
      T (operator (I n) R₁ X x) = operator (I n) R X (T x) := by
    have heq := hι.equalizer (T.continuous.comp (continuous_operator (I n) R₁ X))
      ((continuous_operator (I n) R X).comp T.continuous) (funext fun y => by
        obtain ⟨v, rfl⟩ := e.surjective y
        change T (operator (I n) R₁ X (j v)) = operator (I n) R X (T (j v))
        rw [← he.2, hT, hT, hf.2])
    exact congrFun heq x
  have hG := map_representation_complex_of_lie R₁ R hR₁ hR T hLie
  let L : D n R₁ →L[ℂ] E := (ε n R).comp T
  have hFull (x : D n R₁) : ‖L x‖ ≤ C * ∑ Ys ∈ S, ‖derivativeCLM (I n) R₁ Ys x‖ := by
    refine hι.induction_on
      (p := fun y => ‖L y‖ ≤ C * ∑ Ys ∈ S, ‖derivativeCLM (I n) R₁ Ys y‖) x ?_ ?_
    · exact isClosed_le (continuous_norm.comp L.continuous)
        (continuous_const.mul (continuous_finsetSum S fun Ys _ =>
          continuous_norm.comp (derivativeCLM (I n) R₁ Ys).continuous))
    · intro v
      obtain ⟨w, rfl⟩ := e.surjective v
      change ‖ε n R (T (j w))‖ ≤ C * ∑ Ys ∈ S, ‖derivativeCLM (I n) R₁ Ys (j w)‖
      rw [hT]
      exact hb w
  let eS := ComplexStandardCompactBanach.derivativeEquiv (n := n) ds
  refine ⟨L.toLinearMap.comp eS.toLinearMap, S, C * S.card, ?_, ?_, ?_⟩
  · intro w
    change ε n R (T (j w)) = _
    rw [hT]
  · intro g h h' hh'
    have hS : h' = ComplexStandardCompactBanach.translate ds g h := Subtype.ext hh'
    change ε n R (T (eS h')) = R g (ε n R (T (eS h)))
    rw [hS]
    change ε n R (T (ComplexStandardCompactBanach.derivativeEquiv ds
      (ComplexStandardCompactBanach.translate ds g h))) = _
    rw [ComplexStandardCompactBanach.derivativeEquiv_translate, hG,
      derivativeCLM_nil_representation_complex]
  · intro h B hB
    let x := eS h
    have hterm (Xs : List (M n)) (hXs : Xs ∈ S) : ‖derivativeCLM (I n) R₁ Xs x‖ ≤ B := by
      have hx : (toSmooth (I n) R₁ x).val = ComplexStandardCompactBanach.embed ds h :=
        ComplexStandardCompactBanach.toSmooth_derivativeEquiv ds h
      obtain ⟨f', hf', hEq⟩ := iteratedLieDerivative_embed_complex ds Xs h
      rw [derivativeCLM_apply, hx, hEq]
      apply norm_embed_le_complex ds
      intro k hk
      rw [hf']
      exact hB Xs hXs k hk
    change ‖L x‖ ≤ C * S.card * B
    calc
      _ ≤ C * ∑ Xs ∈ S, ‖derivativeCLM (I n) R₁ Xs x‖ := hFull x
      _ ≤ C * (S.card * B) := by
        apply mul_le_mul_of_nonneg_left _ hC
        simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul S
          (fun Xs => ‖derivativeCLM (I n) R₁ Xs x‖) B hterm
      _ = _ := by ring

/-- The minimal principal series of `GL_n(ℂ)` have the Banach extension property. -/
theorem complexPrincipalSeriesBanachExtension : ComplexPrincipalSeriesBanachExtensionStatement.{uE} := by
  intro n ds _
  by_cases hn : 0 < n
  · exact principalSeriesBanachExtension_of_pos hn ds
  · obtain rfl := Nat.eq_zero_of_not_pos hn
    exact RealPrincipalSeriesBanachExtension.principalSeriesBanachExtension_zero
      (complexPositionCharacter ds)

end Langlands.NormalizedIntertwining.Archimedean
