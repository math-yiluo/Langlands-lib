import Langlands.Representation.RealReductive.FullLeviParabolic
import Langlands.Representation.RealReductive.ParabolicRefinementCovariance
import Langlands.Representation.RealReductive.InductionMultiplication
import Langlands.Representation.RealReductive.RefinedStandardInductionStatement

/-! # Restriction of normalized induction from the full Levi to the zero Levi -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open MeasureTheory
open private covariant_at_product exists_inducing_factorization from
  Langlands.Representation.RealReductive.ParabolicRefinementCovariance

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R) (Q : ParabolicPair P.leviGroup)

private theorem sliceCompact_mem (k : P.leviGroup.maximalCompact) : k.val.val ∈ R.maximalCompact :=
  (show ∀ x : P.leviSubgroup, x ∈ P.leviGroup.maximalCompact → x.val ∈ R.maximalCompact by
    rw [P.leviGroup_maximalCompact]; exact fun _ h => h) k.val k.prop

private def sliceCompactForward (k : P.zeroLevi.maximalCompact) : P.leviGroup.maximalCompact :=
  ⟨⟨k.val.val, k.val.prop.1⟩, by
    rw [P.leviGroup_maximalCompact]
    exact (show ∀ x : P.zeroLeviSubgroup, x ∈ P.zeroLevi.maximalCompact → x.val ∈ R.maximalCompact by
      rw [P.zeroLevi_maximalCompact]; exact fun _ h => h) k.val k.prop⟩

private def sliceCompactBackward (k : P.leviGroup.maximalCompact) : P.zeroLevi.maximalCompact :=
  ⟨⟨k.val.val, k.val.prop, fun χ hc =>
    P.sq_eq_one_of_mem_maximalCompact χ hc k.val (P.sliceCompact_mem k)⟩, by
    rw [P.zeroLevi_maximalCompact]
    exact P.sliceCompact_mem k⟩

/-- The compact subgroups of the two Levis have the same elements of `G`. -/
def sliceCompactEquiv : P.zeroLevi.maximalCompact ≃ₜ* P.leviGroup.maximalCompact where
  toFun := P.sliceCompactForward
  invFun := P.sliceCompactBackward
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp continuous_subtype_val

theorem measurePreserving_sliceCompactEquiv : MeasurePreserving P.sliceCompactEquiv
    P.zeroLevi.maximalCompactHaar P.leviGroup.maximalCompactHaar := by
  refine ⟨P.sliceCompactEquiv.continuous.measurable, ?_⟩
  have : IsProbabilityMeasure (P.zeroLevi.maximalCompactHaar.map P.sliceCompactEquiv) :=
    (Measure.isProbabilityMeasure_map_iff P.sliceCompactEquiv.continuous.measurable.aemeasurable).2
      inferInstance
  have : (P.zeroLevi.maximalCompactHaar.map P.sliceCompactEquiv).IsHaarMeasure :=
    P.sliceCompactEquiv.isHaarMeasure_map _
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

local notation "T" => P.sliceParabolic Q
local notation "K" => P.leviGroup.maximalCompact
local notation "K₀" => P.zeroLevi.maximalCompact

variable (δ : HilbertRepresentation.{v,w} Q.zeroLeviSubgroup) (η : Q.ComplexDual)

/-- The coefficient transported to the zero Levi of the sliced pair. -/
def sliceCoefficient : HilbertRepresentation.{v,w} (T).zeroLeviSubgroup where
  Space := δ.Space
  action := δ.action.comp (P.sliceParabolicZeroEquiv Q).symm.toMonoidHom
  continuous_action := δ.continuous_action.comp
    (((P.sliceParabolicZeroEquiv Q).symm.continuous.comp continuous_fst).prodMk continuous_snd)

/-- Restrict the exponent to the trace complement of the outer split part. -/
def sliceExponent : (T).ComplexDual :=
  (show Q.splitPart →ₗ[ℝ] ℂ from η).comp (Submodule.inclusion inf_le_left)

local notation "δ₀" => P.sliceCoefficient Q δ
local notation "η₀" => P.sliceExponent Q η
private def sliceInclusion : P.zeroLeviSubgroup →* P.leviSubgroup := Subgroup.inclusion fun _ h => h.1
local notation "ι" => P.sliceInclusion

private def sliceFunction (ψ : C(K, δ.Space)) : C(K₀, δ.Space) :=
  ψ.comp ⟨P.sliceCompactEquiv, P.sliceCompactEquiv.continuous⟩

private theorem sliceFunction_covariant {ψ : C(K, δ.Space)} (h : Q.IsCompactCovariant δ ψ) :
    (T).IsCompactCovariant (δ₀) (P.sliceFunction Q δ ψ) := by
  intro k m hk hm
  exact h (P.sliceCompactEquiv k) (ι m) (P.sliceCompactEquiv ⟨m, hk⟩).prop
    ((P.sliceParabolicZeroEquiv Q).symm ⟨m, hm⟩).prop

private theorem sliceFunction_surjective {φ : C(K₀, δ.Space)} (h : (T).IsCompactCovariant (δ₀) φ) :
    ∃ ψ : C(K, δ.Space), Q.IsCompactCovariant δ ψ ∧ P.sliceFunction Q δ ψ = φ := by
  refine ⟨φ.comp ⟨P.sliceCompactEquiv.symm, P.sliceCompactEquiv.symm.continuous⟩, ?_, rfl⟩
  intro k m hk hm
  exact h (P.sliceCompactEquiv.symm k) (P.sliceCompactEquiv.symm ⟨m, hk⟩).val
    (P.sliceCompactEquiv.symm ⟨m, hk⟩).prop (P.sliceParabolicZeroEquiv Q ⟨m, hm⟩).prop

private theorem sliceFunction_extension {ψ : C(K, δ.Space)} (h : Q.IsCompactCovariant δ ψ)
    (g : P.zeroLeviSubgroup) :
    (T).compactExtension (δ₀) (η₀) (P.sliceFunction Q δ ψ) g = Q.compactExtension δ η ψ (ι g) := by
  obtain ⟨k, s, rfl⟩ := (T).exists_compact_mul_inducing g
  obtain ⟨m, X, n, hs⟩ := exists_inducing_factorization (T) s
  have hn : ι n.val ∈ Q.nilradicalSubgroup := by
    have hn' : n.val.val ∈ (T).nilradicalSubgroup.map P.zeroLeviSubgroup.subtype :=
      ⟨_, n.prop, rfl⟩
    rw [P.sliceParabolic_nilradicalSubgroup Q] at hn'
    obtain ⟨y, hy, he⟩ := hn'
    exact (show y = ι n.val from Subtype.ext he) ▸ hy
  let Y : Q.splitPart := ⟨X, X.prop.1⟩
  have ha : ι ((T).splitPartExp X).val = (Q.splitPartExp Y).val := by
    apply P.leviGroup.toUnits_injective
    rw [coe_splitPartExp, coe_splitPartExp, P.leviGroup.toUnits_exp]
    exact P.zeroLevi.toUnits_exp _
  have hf := P.sliceFunction_covariant Q δ h
  rw [← hs, map_mul, map_mul, map_mul, ha,
    covariant_at_product (T) (compactExtension_mul hf) k m X n, compactExtension_apply_compact hf, P.sliceParabolic_rho]
  have he := covariant_at_product Q (ν := η) (compactExtension_mul h) (P.sliceCompactEquiv k)
      ((P.sliceParabolicZeroEquiv Q).symm m) Y ⟨_, hn⟩
  rw [compactExtension_apply_compact h] at he
  exact he.symm

private def sliceLp : Lp δ.Space 2 P.leviGroup.maximalCompactHaar →ₗᵢ[ℂ]
    Lp δ.Space 2 P.zeroLevi.maximalCompactHaar :=
  Lp.compMeasurePreservingₗᵢ ℂ P.sliceCompactEquiv P.measurePreserving_sliceCompactEquiv

private theorem sliceLp_apply (ψ : C(K, δ.Space)) :
    P.sliceLp Q δ (ContinuousMap.toLp 2 P.leviGroup.maximalCompactHaar ℂ ψ) =
      ContinuousMap.toLp 2 P.zeroLevi.maximalCompactHaar ℂ (P.sliceFunction Q δ ψ) := by
  have h := P.measurePreserving_sliceCompactEquiv
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving _ h).trans ((h.quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 2) (μ := P.leviGroup.maximalCompactHaar) (𝕜 := ℂ) ψ)).trans
      (ContinuousMap.coeFn_toLp (p := 2) (μ := P.zeroLevi.maximalCompactHaar) (𝕜 := ℂ)
        (P.sliceFunction Q δ ψ)).symm)

local notation "V" => Q.normalizedInductionSpace δ η
local notation "V₀" => normalizedInductionSpace (T) (δ₀) (η₀)

private theorem sliceLp_mem (f : V) : P.sliceLp Q δ f.val ∈ (V₀) := by
  have hc : IsClosed ((V₀) : Set (Lp (δ₀).Space 2 P.zeroLevi.maximalCompactHaar)) :=
    Submodule.isClosed_topologicalClosure _
  refine closure_minimal ?_ (hc.preimage (P.sliceLp Q δ).continuous) f.prop
  rintro _ ⟨F, rfl⟩
  have hf := isCompactCovariant_normalizedInductionCompactRestriction F
  change P.sliceLp Q δ (ContinuousMap.toLp 2 P.leviGroup.maximalCompactHaar ℂ
    (Q.normalizedInductionCompactRestriction δ η F)) ∈ (V₀)
  rw [P.sliceLp_apply]
  exact ((T).compactPictureVector (η₀) (P.sliceFunction_covariant Q δ hf)).prop

private def sliceIsometry : (V) →ₗᵢ[ℂ] (V₀) where
  toFun f := ⟨_, P.sliceLp_mem Q δ η f⟩
  map_add' f g := Subtype.ext (map_add (P.sliceLp Q δ) f.val g.val)
  map_smul' c f := Subtype.ext (map_smul (P.sliceLp Q δ) c f.val)
  norm_map' f := (P.sliceLp Q δ).norm_map f.val

private theorem sliceIsometry_apply {ψ : C(K, δ.Space)} (h : Q.IsCompactCovariant δ ψ) :
    P.sliceIsometry Q δ η (Q.compactPictureVector η h) =
      (T).compactPictureVector (η₀) (P.sliceFunction_covariant Q δ h) :=
  Subtype.ext (P.sliceLp_apply Q δ ψ)

private theorem sliceIsometry_surjective : Function.Surjective (P.sliceIsometry Q δ η) := by
  intro y
  have hc := (P.sliceIsometry Q δ η).isometry.isClosedEmbedding.isClosed_range
  refine closure_minimal ?_ hc ((T).denseRange_normalizedInductionEmbed (δ₀) (η₀) y)
  rintro _ ⟨F, rfl⟩
  have hf := isCompactCovariant_normalizedInductionCompactRestriction F
  obtain ⟨ψ, hψ, he⟩ := P.sliceFunction_surjective Q δ hf
  refine ⟨Q.compactPictureVector η hψ, ?_⟩
  rw [P.sliceIsometry_apply, normalizedInductionEmbed_eq_compactPictureVector]
  exact compactPictureVector_congr he _ _

/-- The isometric equivalence between normalized induction restricted from the full Levi
and normalized induction for the sliced pair. -/
def sliceInductionEquivalence : (V) ≃ₗᵢ[ℂ] (V₀) :=
  LinearIsometryEquiv.ofSurjective (P.sliceIsometry Q δ η) (P.sliceIsometry_surjective Q δ η)

theorem sliceInductionEquivalence_intertwines (g : P.zeroLeviSubgroup) (x : V) :
    P.sliceInductionEquivalence Q δ η
      (((Q.normalizedInduction δ η).restrictToZeroLevi P).action g x) =
    (T).normalizedInductionRep (δ₀) (η₀) g (P.sliceInductionEquivalence Q δ η x) := by
  let e := P.sliceIsometry Q δ η
  let a := Q.normalizedInductionRep δ η (ι g)
  let b := (T).normalizedInductionRep (δ₀) (η₀) g
  suffices e ∘ a = b ∘ e from congrFun this x
  refine ext_compactPictureVector (e.continuous.comp a.continuous) (b.continuous.comp e.continuous)
    fun ψ h => ?_
  simp only [Function.comp_apply, e, a, b, normalizedInductionRep_compactPictureVector,
    sliceIsometry_apply]
  rw [normalizedInductionRep_compactPictureVector (ν := η₀) g (P.sliceFunction_covariant Q δ h)]
  apply compactPictureVector_congr
  ext k
  exact (P.sliceFunction_extension Q δ η h (g⁻¹ * k)).symm

end Langlands.RealReductive.ParabolicPair
