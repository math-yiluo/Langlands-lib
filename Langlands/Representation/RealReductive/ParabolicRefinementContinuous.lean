import Langlands.Representation.RealReductive.ParabolicRefinementCovariance
import Langlands.Representation.RealReductive.InductionContinuousVectors
import Langlands.Representation.RealReductive.ParabolicEvaluation
import Mathlib.MeasureTheory.Integral.Prod

/-! # The norm of currying in parabolic induction in stages -/

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace Langlands.RealReductive.ParabolicPair

open private exists_inducing_factorization inducingRep_inv_at_product from
  Langlands.Representation.RealReductive.ParabolicRefinementCovariance

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi)
  {σ : HilbertRepresentation.{v, w} Q.zeroLeviSubgroup} {νQ : Q.ComplexDual}
  {νP : P.ComplexDual} {f : G → σ.Space}

local notation "τ" => Q.normalizedInduction σ νQ
local notation "K" => R.maximalCompact
local notation "K₀" => P.zeroLevi.maximalCompact

/-- The slice of a continuous ambient function over the compact subgroup of the outer zero Levi. -/
def refinementSection (hc : Continuous f) (g : G) : C(K₀, σ.Space) :=
  ⟨fun k => f (g * ((k : P.zeroLeviSubgroup) : G)),
    hc.comp (continuous_const.mul (continuous_subtype_val.comp continuous_subtype_val))⟩

variable (hf : ∀ (g : G) (s : (P.refinement Q).inducingSubgroup),
  f (g * s) = (P.refinement Q).inducingRep (P.refinementCoefficient Q σ)
    (P.parabolicRefinementParameter Q νQ νP) s⁻¹ (f g)) (hc : Continuous f)

include hf in
/-- Each slice gives an inner compact-picture vector. -/
theorem isCompactCovariant_refinementSection (g : G) :
    Q.IsCompactCovariant σ (P.refinementSection Q hc g) := by
  intro k m hmK hm
  let s : Q.inducingSubgroup := ⟨m, Q.leviSubgroup_le_inducingSubgroup hm.1⟩
  have h := P.refinementSlice_covariant Q (σ := σ) (νQ := νQ) (νP := νP) (f := f) hf g k s
  rw [Q.inducingRep_of_mem σ νQ (m := s⁻¹) (Q.zeroLeviSubgroup.inv_mem hm)] at h
  exact h

/-- The inner compact-picture vector associated with `m ↦ f(g m)`. -/
def refinementCurry (g : G) : Q.normalizedInductionSpace σ νQ :=
  Q.compactPictureVector νQ (P.isCompactCovariant_refinementSection Q hf hc g)

theorem continuous_refinementCurry : Continuous (P.refinementCurry Q hf hc) := by
  apply Continuous.subtype_mk
  change Continuous fun g => ContinuousMap.toLp 2 P.zeroLevi.maximalCompactHaar ℂ
    (P.refinementSection Q hc g)
  exact (ContinuousMap.toLp 2 P.zeroLevi.maximalCompactHaar ℂ).continuous.comp
    (ContinuousMap.continuous_of_continuous_uncurry _ (hc.comp (continuous_fst.mul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))))

include hf in
private theorem compactExtension_refinementSection (g : G) (m : P.zeroLeviSubgroup) :
    Q.compactExtension σ νQ (P.refinementSection Q hc g) m = f (g * (m : G)) := by
  obtain ⟨k, s, h⟩ := Q.exists_compact_mul_inducing m
  rw [Q.compactExtension_eq (P.isCompactCovariant_refinementSection Q hf hc g) h, ← h]
  exact (P.refinementSlice_covariant Q (σ := σ) (νQ := νQ) (νP := νP) (f := f) hf g k s).symm

/-- The curried continuous section satisfies the outer induced-picture covariance. -/
theorem refinementCurry_covariant (g : G) (s : P.inducingSubgroup) :
    P.refinementCurry Q hf hc (g * s) = P.inducingRep (τ) νP s⁻¹
      (P.refinementCurry Q hf hc g) := by
  obtain ⟨m, H, n, hs⟩ := exists_inducing_factorization P s
  rw [inducingRep_inv_at_product P (τ) νP s m H n hs]
  let c := Complex.exp (-(νP H + (P.rho H : ℂ)))
  have hψ := P.isCompactCovariant_refinementSection Q hf hc g
  change _ = c • Q.normalizedInductionRep σ νQ m⁻¹ (Q.compactPictureVector νQ hψ)
  rw [Q.normalizedInductionRep_compactPictureVector]
  have heq : P.refinementSection Q hc (g * s) = c • Q.compactTranslate νQ m⁻¹ hψ := by
    ext k
    change f ((g * (s : G)) * ((k : P.zeroLeviSubgroup) : G)) =
      c • Q.compactExtension σ νQ (P.refinementSection Q hc g) (m⁻¹⁻¹ * k)
    rw [inv_inv, P.compactExtension_refinementSection Q hf hc, ← hs]
    exact P.refinementSlice_mul_outer Q (σ := σ) (νQ := νQ) (νP := νP) (f := f) hf g m k H n
  apply Subtype.ext
  change ContinuousMap.toLp 2 P.zeroLevi.maximalCompactHaar ℂ
    (P.refinementSection Q hc (g * s)) = c • ContinuousMap.toLp 2 P.zeroLevi.maximalCompactHaar ℂ
      (Q.compactTranslate νQ m⁻¹ hψ)
  rw [heq, map_smul]

/-- Restricting the curried section to the ambient compact subgroup gives its outer profile. -/
def refinementOuterProfile : C(K, Q.normalizedInductionSpace σ νQ) :=
  ⟨fun k => P.refinementCurry Q hf hc k, (P.continuous_refinementCurry Q hf hc).comp
    continuous_subtype_val⟩

/-- The outer profile satisfies the compact-picture covariance. -/
theorem isCompactCovariant_refinementOuterProfile :
    P.IsCompactCovariant (τ) (P.refinementOuterProfile Q hf hc) := by
  intro k m hmK hm
  let s : P.inducingSubgroup := ⟨m, P.leviSubgroup_le_inducingSubgroup hm.1⟩
  have h := P.refinementCurry_covariant Q hf hc (k : G) s
  rw [P.inducingRep_of_mem (τ) νP (m := s⁻¹) (P.zeroLeviSubgroup.inv_mem hm)] at h
  exact h

private theorem norm_sq_eq_integral_of_aeEq {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] {μ : Measure X}
    (x : Lp E 2 μ) (a : X → E) (h : x =ᵐ[μ] a) : ‖x‖ ^ 2 = ∫ k, ‖a k‖ ^ 2 ∂μ := by
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def]
  simp only [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, integral_ofReal,
    RCLike.ofReal_re]
  exact integral_congr_ae (h.mono fun _ hk => congrArg (fun y : E => ‖y‖ ^ 2) hk)

/-- The outer profile of the curried section has the same `L²` norm as the direct compact
restriction. -/
theorem norm_refinementOuterProfile :
    ‖ContinuousMap.toLp 2 R.maximalCompactHaar ℂ (P.refinementOuterProfile Q hf hc)‖ =
      ‖ContinuousMap.toLp 2 R.maximalCompactHaar ℂ
        (⟨fun k : K => f k, hc.comp continuous_subtype_val⟩ : C(K, σ.Space))‖ := by
  have := R.t2Space
  have : SecondCountableTopologyEither K (Q.normalizedInductionSpace σ νQ) :=
    secondCountableTopologyEither_of_left _ _
  have : SecondCountableTopologyEither K σ.Space := secondCountableTopologyEither_of_left _ _
  let μ := R.maximalCompactHaar
  let μ₀ := P.zeroLevi.maximalCompactHaar
  let ψ : C(K, σ.Space) := ⟨fun k => f k, hc.comp continuous_subtype_val⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_eq_integral_of_aeEq _ _ (ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ)
      (P.refinementOuterProfile Q hf hc)),
    norm_sq_eq_integral_of_aeEq _ _ (ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℂ) ψ)]
  have hinner (g : G) : ‖P.refinementCurry Q hf hc g‖ ^ 2 =
      ∫ k : K₀, ‖f (g * ((k : P.zeroLeviSubgroup) : G))‖ ^ 2 ∂μ₀ :=
    norm_sq_eq_integral_of_aeEq _ _ (Q.coeFn_compactPictureVector (ν := νQ)
      (P.isCompactCovariant_refinementSection Q hf hc g))
  have hcont : Continuous fun p : K × K₀ => ‖f ((p.1 : G) *
      ((p.2 : P.zeroLeviSubgroup) : G))‖ ^ 2 :=
    (hc.comp ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).norm.pow _
  calc
    _ = ∫ k : K, ∫ k₀ : K₀, ‖f ((k : G) * ((k₀ : P.zeroLeviSubgroup) : G))‖ ^ 2 ∂μ₀ ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun k => hinner k)
    _ = ∫ k₀ : K₀, ∫ k : K, ‖f ((k : G) * ((k₀ : P.zeroLeviSubgroup) : G))‖ ^ 2 ∂μ ∂μ₀ :=
      integral_integral_swap (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    _ = ∫ _ : K₀, ∫ k : K, ‖f (k : G)‖ ^ 2 ∂μ ∂μ₀ := by
      apply integral_congr_ae
      filter_upwards with k₀
      exact integral_mul_right_eq_self (μ := μ) (fun k : K => ‖f (k : G)‖ ^ 2)
        (P.zeroLeviCompactMap k₀)
    _ = _ := by simp [μ₀, ψ]

end Langlands.RealReductive.ParabolicPair
