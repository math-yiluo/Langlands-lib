import Langlands.Galois.Local.SeparableUnramifiedCompletedIntegers
import Langlands.Analysis.Local.AdicUnitBallProof

/-! Comparing the two unramified integer rings by the filtration of the unit ball. -/

noncomputable section

namespace Langlands.LocalGalois.Separable.UnramifiedCompletion

open ValuativeRel UniformSpace.Completion
open scoped NNReal

universe u

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

private lemma norm_fixedIntegerToField (x : fixedFieldIntegers F) :
    ‖fixedIntegerToField F x‖ = (fixedFieldValuation F x : ℝ) := by
  change ‖((fixedFieldEquiv F).symm x : CompletedField F)‖ = _
  rw [UniformSpace.Completion.norm_coe]
  rfl

private lemma fixedInteger_pow (π : fixedFieldIntegers F) (n : ℕ)
    (a : fixedFieldIntegers F) :
    a ∈ Ideal.span {π} ^ n ↔ ‖fixedIntegerToField F a‖ ≤ ‖fixedIntegerToField F π‖ ^ n := by
  rw [Ideal.span_singleton_pow, ← norm_pow, ← map_pow, norm_fixedIntegerToField,
    norm_fixedIntegerToField, NNReal.coe_le_coe]
  change a ∈ (Ideal.span {π ^ n} : Set (fixedFieldIntegers F)) ↔ _
  rw [Valuation.integer.coe_span_singleton_eq_setOfPred_le_v_coe]
  rfl

private lemma dense_fixedIntegerToField (x : CompletedField F) (hx : ‖x‖ ≤ 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ a : fixedFieldIntegers F, dist x (fixedIntegerToField F a) < ε := by
  obtain ⟨y, hy⟩ := Metric.denseRange_iff.mp
    (denseRange_coe (α := NormedFixedField F)) x (min ε 1) (lt_min hε zero_lt_one)
  obtain ⟨he, h1⟩ := lt_min_iff.mp hy
  have h : ‖(y : CompletedField F)‖ ≤ 1 := by
    rw [← dist_zero_right]
    refine (IsUltrametricDist.dist_triangle_max _ x _).trans (max_le ?_ ?_)
    · rw [dist_comm]
      exact h1.le
    · rwa [dist_zero_right]
  rw [UniformSpace.Completion.norm_coe] at h
  have hi : fixedFieldValuation F (fixedFieldEquiv F y) ≤ 1 := NNReal.coe_le_coe.mp h
  exact ⟨⟨fixedFieldEquiv F y, hi⟩, he⟩

private lemma fixedInteger_action (σ : Gal(inertiaFixedField F/F)) (a : fixedFieldIntegers F) :
    fixedIntegerToField F
        (Langlands.GroupScheme.Descent.FiniteUnramified.fixedFieldIntegerAut F σ a) =
      completedFieldAut F σ (fixedIntegerToField F a) := by
  change _ = completedFieldAut F σ ((fixedFieldEquiv F).symm a : CompletedField F)
  rw [completedFieldAut_coe]
  rfl

private lemma integerRing_extension :
    ∃ g : Integers F →+* CompletedField F,
      (∀ a, g (algebraMap (fixedFieldIntegers F) (Integers F) a) = fixedIntegerToField F a) ∧
      Function.Injective g ∧ (∀ x : CompletedField F, x ∈ Set.range g ↔ ‖x‖ ≤ 1) ∧
      ∀ h : Integers F →+* CompletedField F,
        (∀ a, h (algebraMap (fixedFieldIntegers F) (Integers F) a) = fixedIntegerToField F a) →
        (∀ y, ‖h y‖ ≤ 1) → h = g := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have hpos : 0 < ‖fixedIntegerToField F (integerToFixedField F π)‖ := by
    change 0 < ‖algebraMap F (CompletedField F) (π : F)‖
    apply norm_pos_iff.mpr
    exact (map_ne_zero_iff _ (algebraMap F (CompletedField F)).injective).mpr
      (fun h => hπ.ne_zero (Subtype.ext h))
  have hlt : ‖fixedIntegerToField F (integerToFixedField F π)‖ < 1 := by
    rw [norm_fixedIntegerToField, ← NNReal.coe_one, NNReal.coe_lt_coe]
    exact (Valuation.HasExtension.val_map_lt_one_iff (valuation F) (fixedFieldValuation F) π).mpr
      (Valuation.integer.v_irreducible_lt_one (v := valuation F) hπ)
  have h := Langlands.AdicUnitBall.comparison (integerToFixedField F π) (fixedIntegerToField F)
    hpos hlt (fixedInteger_pow F _) (dense_fixedIntegerToField F)
  rw [← maximalIdeal_before_eq_span_uniformizer F hπ] at h
  exact h

private lemma extension_action (g : Integers F →+* CompletedField F)
    (hbase : ∀ a, g (algebraMap (fixedFieldIntegers F) (Integers F) a) = fixedIntegerToField F a)
    (hb : ∀ y, ‖g y‖ ≤ 1)
    (huniq : ∀ h : Integers F →+* CompletedField F,
      (∀ a, h (algebraMap (fixedFieldIntegers F) (Integers F) a) = fixedIntegerToField F a) →
      (∀ y, ‖h y‖ ≤ 1) → h = g)
    (σ : Gal(inertiaFixedField F/F)) (y : Integers F) :
    g (integerAut F σ y) = completedFieldAut F σ (g y) := by
  let L := CompletedField F
  let τ := completedFieldAut F σ
  let H := τ.symm.toRingHom.comp (g.comp (integerAut F σ).toRingHom)
  have he : H = g := by
    apply huniq
    · intro a
      change τ.symm (g (integerAut F σ (algebraMap (fixedFieldIntegers F) (Integers F) a))) = _
      rw [integerAut_algebraMap, hbase, fixedInteger_action]
      exact τ.symm_apply_apply _
    · intro a
      have hn (z : L) : ‖τ z‖ = ‖z‖ :=
        (completedFieldAut_isometry F σ).norm_map_of_map_zero (map_zero _) z
      change ‖τ.symm (g (integerAut F σ a))‖ ≤ 1
      rw [← hn, τ.apply_symm_apply]
      exact hb _
  exact τ.symm_apply_eq.mp (DFunLike.congr_fun he y)

/-- The integral comparison is canonical and Galois equivariant. -/
theorem completedIntegers : CompletedIntegersStatement.{u} := by
  intro F _ _ _ _
  let L := CompletedField F
  let j := algebraMap ↥𝒪[L] L
  obtain ⟨g, hbase, hinj, hrange, huniq⟩ := integerRing_extension F
  have hb (y : Integers F) : ‖g y‖ ≤ 1 := (hrange _).mp ⟨y, rfl⟩
  have hmem (y : Integers F) : g y ∈ 𝒪[L] := by
    obtain ⟨z, hz⟩ := (completed_integer_iff F _).mpr (hb y)
    rw [← hz]
    exact z.property
  let f : Integers F →ₐ[𝒪[F]] ↥𝒪[L] :=
    { g.codRestrict 𝒪[L] hmem with
      commutes' := fun r => Subtype.ext (hbase (integerToFixedField F r)) }
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      exact hinj (congrArg j h)
    · intro z
      obtain ⟨y, hy⟩ := (hrange (j z)).mpr ((completed_integer_iff F _).mp ⟨z, rfl⟩)
      exact ⟨y, Subtype.ext hy⟩
  refine ⟨AlgEquiv.ofBijective f hf, hbase, ?_, ?_⟩
  · exact extension_action F g hbase hb huniq
  · intro e' he'
    have he : j.comp e'.toRingHom = g := by
      apply huniq _ he'
      intro y
      exact (completed_integer_iff F _).mp ⟨e' y, rfl⟩
    apply AlgEquiv.ext
    intro y
    apply Subtype.ext
    change j (e' y) = g y
    exact DFunLike.congr_fun he y

end Langlands.LocalGalois.Separable.UnramifiedCompletion
