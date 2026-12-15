import Langlands.Representation.RealReductive.VoganThetaLeviInnerType
import Langlands.Representation.RealReductive.VoganDirectSumLabels
import Langlands.Representation.RealReductive.InductionContinuousVectors
import Langlands.Representation.RealReductive.InductionFrobenius
import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth

/-! # Occurrence of compact types in principal series induced from characters -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean.HarishChandraPair MeasureTheory

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace ParabolicPair.compactLeviMeasurableSpace
  ParabolicPair.compactLeviBorelSpace

universe u v w z t i

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganCompactType

variable (μ : VoganCompactType.{u,v,w} R) {P : ParabolicPair R}
  (δ : P.zeroLeviSubgroup →* ℂˣ) (hδ : Continuous δ) (ν : P.ComplexDual)
  (l : μ.module.Space →ₗ[ℂ] ℂ)

local notation "σ" => HilbertRepresentation.ofCharacter δ hδ

/-- Compact matrix coefficients, with the group variable inverted for left translation. -/
def inverseCoefficient : μ.module.Space →ₗ[ℂ] C(R.maximalCompact, ℂ) where
  toFun x := ⟨fun k => l (μ.module.groupAction k⁻¹ x),
    (μ.module.isGKModule.2.1 x l).comp continuous_inv⟩
  map_add' x y := ContinuousMap.ext fun k => by simp
  map_smul' c x := ContinuousMap.ext fun k => by simp

/-- Project a coefficient onto functions with the required right covariance. -/
def averagedCoefficient : μ.module.Space →ₗ[ℂ] C(R.maximalCompact, (σ).Space) where
  toFun x := P.compactAverageMap (σ) (μ.inverseCoefficient l x)
  map_add' x y := by
    ext k
    change P.compactAverage (σ) (μ.inverseCoefficient l (x + y)) k =
      P.compactAverage (σ) (μ.inverseCoefficient l x) k + P.compactAverage (σ) (μ.inverseCoefficient l y) k
    unfold ParabolicPair.compactAverage
    rw [map_add, ← integral_add (P.integrable_compactAverage_integrand (σ) (μ.inverseCoefficient l x) k)
      (P.integrable_compactAverage_integrand (σ) (μ.inverseCoefficient l y) k)]
    apply integral_congr_ae
    filter_upwards with m
    exact map_add ((σ).action (P.compactLeviToZeroLevi m))
      (μ.inverseCoefficient l x (k * m)) (μ.inverseCoefficient l y (k * m))
  map_smul' c x := by
    ext k
    change P.compactAverage (σ) (μ.inverseCoefficient l (c • x)) k =
      c • P.compactAverage (σ) (μ.inverseCoefficient l x) k
    unfold ParabolicPair.compactAverage
    rw [map_smul, ← integral_smul]
    apply integral_congr_ae
    filter_upwards with m
    exact map_smul ((σ).action (P.compactLeviToZeroLevi m)) c (μ.inverseCoefficient l x (k * m))

theorem averagedCoefficient_covariant (x : μ.module.Space) :
    P.IsCompactCovariant (σ) (μ.averagedCoefficient δ hδ l x) :=
  P.isCompactCovariant_compactAverage (σ) (μ.inverseCoefficient l x)

theorem averagedCoefficient_translate (k : R.maximalCompact) (x : μ.module.Space) :
    P.compactTranslate ν (k : G) (μ.averagedCoefficient_covariant δ hδ l x) =
      μ.averagedCoefficient δ hδ l (μ.module.groupAction k x) := by
  apply ContinuousMap.ext
  intro a
  rw [ParabolicPair.compactTranslate_apply_compact]
  change P.compactAverage (σ) (μ.inverseCoefficient l x) (k⁻¹ * a) =
    P.compactAverage (σ) (μ.inverseCoefficient l (μ.module.groupAction k x)) a
  unfold ParabolicPair.compactAverage
  apply integral_congr_ae
  filter_upwards with m
  change (σ).action _ (l (μ.module.groupAction (k⁻¹ * a * (m : R.maximalCompact))⁻¹ x)) =
    (σ).action _ (l (μ.module.groupAction (a * (m : R.maximalCompact))⁻¹ (μ.module.groupAction k x)))
  rw [mul_assoc, mul_inv_rev, inv_inv, map_mul, Module.End.mul_apply]

theorem averagedCoefficient_one (x : μ.module.Space)
    (hx : ∀ m : P.compactLevi,
      μ.module.groupAction m x = (δ (P.compactLeviToZeroLevi m) : ℂ) • x) :
    μ.averagedCoefficient δ hδ l x 1 = l x := by
  have h (m : P.compactLevi) : μ.inverseCoefficient l x m =
      (σ).action (P.compactLeviToZeroLevi m)⁻¹ (l x) := by
    change l (μ.module.groupAction (m⁻¹ : P.compactLevi) x) =
      (δ (P.compactLeviToZeroLevi m)⁻¹ : ℂ) • l x
    rw [hx, map_inv, map_smul]
  change (∫ m : P.compactLevi, (σ).action (P.compactLeviToZeroLevi m)
    (μ.inverseCoefficient l x (1 * (m : R.maximalCompact))) ∂P.compactLeviHaar) = l x
  trans ∫ _ : P.compactLevi, l x ∂P.compactLeviHaar
  · apply integral_congr_ae
    filter_upwards with m
    rw [one_mul, h]
    exact P.action_action_inv (σ) _ _
  · change (∫ _ : P.compactLevi, (l x : ℂ) ∂P.compactLeviHaar) = l x
    rw [integral_const, probReal_univ, one_smul]

/-- The projected coefficient gives a vector in the Hilbert induction. -/
def characterInductionMap : μ.module.Space →ₗ[ℂ] P.normalizedInductionSpace (σ) ν :=
  LinearMap.codRestrict (P.normalizedInductionSpace (σ) ν)
    ((ContinuousMap.toLp 2 R.maximalCompactHaar ℂ :
      C(R.maximalCompact, (σ).Space) →L[ℂ] Lp (σ).Space 2 R.maximalCompactHaar).toLinearMap ∘ₗ
        μ.averagedCoefficient δ hδ l)
    fun x => P.toLp_mem_normalizedInductionSpace (σ) ν (μ.averagedCoefficient_covariant δ hδ l x)

theorem characterInductionMap_intertwines (k : R.maximalCompact) (x : μ.module.Space) :
    μ.characterInductionMap δ hδ ν l (μ.module.groupAction k x) =
      (P.normalizedInduction (σ) ν).action k (μ.characterInductionMap δ hδ ν l x) := by
  change P.compactPictureVector ν (μ.averagedCoefficient_covariant δ hδ l (μ.module.groupAction k x)) =
    P.normalizedInductionRep (σ) ν k (P.compactPictureVector ν (μ.averagedCoefficient_covariant δ hδ l x))
  rw [ParabolicPair.normalizedInductionRep_compactPictureVector]
  exact ParabolicPair.compactPictureVector_congr (μ.averagedCoefficient_translate δ hδ ν l k x).symm _ _

theorem characterInductionMap_ne_zero (x : μ.module.Space) (hl : l x ≠ 0)
    (hx : ∀ m : P.compactLevi,
      μ.module.groupAction m x = (δ (P.compactLeviToZeroLevi m) : ℂ) • x) :
    μ.characterInductionMap δ hδ ν l x ≠ 0 := by
  let _ : T2Space G := R.t2Space
  intro h
  have hLp : ContinuousMap.toLp 2 R.maximalCompactHaar ℂ (μ.averagedCoefficient δ hδ l x) = 0 :=
    congrArg Subtype.val h
  have he : μ.averagedCoefficient δ hδ l x = 0 :=
    (ContinuousMap.toLp_injective (p := 2) R.maximalCompactHaar (𝕜 := ℂ)) (hLp.trans (map_zero _).symm)
  exact hl ((μ.averagedCoefficient_one δ hδ l x hx).symm.trans (DFunLike.congr_fun he 1))

/-- A compact intertwiner into an admissible representation yields occurrence
in every Harish-Chandra model of an equivalent Hilbert representation. -/
theorem occursIn_of_hilbert_intertwiner {π : HilbertRepresentation.{v,z} G}
    {τ : HilbertRepresentation.{v,t} G} {W : ModuleRep.{v,u,i} R.harishChandraPair}
    (ha : Langlands.Archimedean.IsAdmissible π.action R.maximalCompact)
    (e : π.Space ≃ₗᵢ[ℂ] τ.Space) (he : ∀ g x, e (π.action g x) = τ.action g (e x))
    (hW : R.IsHarishChandraModel τ.toFrechet W) (f : μ.module.Space →ₗ[ℂ] π.Space)
    (hf : ∀ k : R.maximalCompact, ∀ x, f (μ.module.groupAction k x) = π.action k (f x))
    (x : μ.module.Space) (hx : f x ≠ 0) : μ.OccursIn W := by
  let := μ.finite
  have hfin (y : μ.module.Space) : f y ∈ Langlands.Archimedean.kFiniteVectors
      π.toFrechet.linearRepresentation R.maximalCompact := by
    change FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : R.maximalCompact =>
      π.action k (f y)))
    apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range f)
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    exact ⟨_, hf k y⟩
  let F := f.codRestrict (harishChandraSpace R π.toFrechet) (fun y =>
    ⟨hfin y, kFiniteVectors_le_smoothVectorsFrechet R π.toFrechet ha (hfin y)⟩)
  let E := FrechetRepresentation.harishChandraSpaceEquivOfIntertwining R
    (π₁ := π.toFrechet) (π₂ := τ.toFrechet) e.toContinuousLinearEquiv he
  obtain ⟨ρ, d, hρ, a, ha', _⟩ := hW
  let T := a.symm.toLinearMap.comp (E.toLinearMap.comp F)
  have hT (k : R.maximalCompact) (y : μ.module.Space) :
      T (μ.module.groupAction k y) = W.groupAction k (T y) := by
    apply a.injective
    change a (a.symm (E (F (μ.module.groupAction k y)))) = a (W.groupAction k (T y))
    rw [a.apply_symm_apply, show a (W.groupAction k (T y)) = ρ k (a (T y)) from ha' k (T y)]
    change _ = ρ k (a (a.symm (E (F y))))
    rw [a.apply_symm_apply]
    apply Subtype.ext
    rw [hρ.1]
    change e (f (μ.module.groupAction k y)) = τ.action k (e (f y))
    rw [hf, he]
  refine ⟨T.intertwiningMap_of_isIntertwiningMap _ _ hT, fun h => hx ?_⟩
  have h0 : T x = 0 := DFunLike.congr_fun h x
  have hF : F x = 0 := E.injective (by
    rw [map_zero]
    exact a.symm.injective (by rw [map_zero]; exact h0))
  exact congrArg Subtype.val hF

end VoganCompactType

/-- The identification on smooth sections extends to all Hilbert vectors. -/
theorem ParabolicPair.IsNormalizedInduction.exists_equivalence {P : ParabolicPair R}
    {σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup} {ν : P.ComplexDual}
    {π : HilbertRepresentation.{v,z} G} (h : P.IsNormalizedInduction σ ν π) :
    ∃ e : (P.normalizedInduction σ ν).Space ≃ₗᵢ[ℂ] π.Space,
      ∀ g x, e ((P.normalizedInduction σ ν).action g x) = π.action g (e x) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun g => ?_⟩
  have hh : (fun x => e.symm (P.normalizedInductionRep σ ν g x)) =
      fun x => π.action g (e.symm x) := by
    apply (P.denseRange_normalizedInductionEmbed σ ν).equalizer
      (e.symm.continuous.comp (P.normalizedInductionRep σ ν g).continuous)
      ((π.action g).continuous.comp e.symm.continuous)
    funext F
    simp only [Function.comp_apply, P.normalizedInductionRep_embed]
    exact e.injective (by rw [e.apply_symm_apply, he])
  exact congrFun hh

variable {ι : Type i} [Fintype ι]

/-- Occurrence in a finite direct sum implies occurrence in some summand. -/
theorem IsPairModuleDirectSum.exists_occursIn {X : ModuleRep.{v,u,w} R.harishChandraPair}
    {Y : ι → ModuleRep.{v,u,z} R.harishChandraPair} (h : IsPairModuleDirectSum X Y)
    {μ : VoganCompactType.{u,v,t} R} (hm : μ.OccursIn X) : ∃ a, μ.OccursIn (Y a) := by
  obtain ⟨f, hf⟩ := hm
  by_contra hn
  apply hf
  apply (h.compactIntertwinerEquiv μ).injective
  rw [map_zero]
  exact funext fun a => Classical.byContradiction fun hne => hn ⟨a, _, hne⟩

/-- Every fine label occurs in the inducing principal series and in at least
one member of its staged decomposition. -/
theorem VoganCharacterData.IsFineCompactLabel.occursIn_inducing
    {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
    {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
    {μ : VoganCompactType.{u,v,w} Q.levi.group}
    {W : ModuleRep.{v,u,z} Q.levi.group.harishChandraPair}
    {Y : ι → ModuleRep.{v,u,z} Q.levi.group.harishChandraPair}
    (hm : γ.IsFineCompactLabel Q P δ ν μ)
    (hi : γ.IsInducingPrincipalSeriesDecomposition Q P δ ν W Y) :
    μ.OccursIn W ∧ ∃ a, μ.OccursIn (Y a) := by
  obtain ⟨ht, hδ, D, π, δ₁, π₁, us, vs, _, hp, hW, _, _, _, _, _, _, hs⟩ := hi
  obtain ⟨e, he⟩ := hp.exists_equivalence
  obtain ⟨x, hx, hm'⟩ := hm.2
  have hmx (m : P.compactLevi) : μ.module.groupAction m x =
      (δ (P.compactLeviToZeroLevi m) : ℂ) • x := by
    obtain ⟨_, h⟩ := hm' (P.compactLeviToZeroLevi m)
    exact h
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  let := P.compactSpace_zeroLeviSubgroup ht.isMinimal
  have ha := P.isAdmissible_normalizedInduction_of_isIrreducible
    (HilbertRepresentation.ofCharacter δ hδ) ν
    (HilbertRepresentation.isUnitary_ofCharacter δ hδ)
    (HilbertRepresentation.isIrreducible_ofCharacter δ hδ)
  have ho : μ.OccursIn W := μ.occursIn_of_hilbert_intertwiner (π := P.normalizedInduction
    (HilbertRepresentation.ofCharacter δ hδ) ν) (τ := π) ha e he hW
    (μ.characterInductionMap δ hδ ν l) (μ.characterInductionMap_intertwines δ hδ ν l) x
    (μ.characterInductionMap_ne_zero δ hδ ν l x (by rw [hl]; exact one_ne_zero) hmx)
  exact ⟨ho, hs.exists_occursIn ho⟩

end Langlands.RealReductive
