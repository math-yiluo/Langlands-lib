import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitOpposition
import Langlands.Representation.RealReductive.MinimalParabolicSimpleRoots
import Langlands.Representation.RealReductive.ExponentialOneParameterLaw

/-! # Restricted roots in a full split chart -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {F : Type*} [RCLike F]
  {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P)

/-- Conjugation at half the logarithm of two squares every element of the radical. -/
theorem square (n : P.nilradicalSubgroup) :
    P.nilradicalLeviConj (P.splitPartExp ((Real.log 2 / 2) • p.H)) n = n * n := by
  obtain ⟨x, rfl⟩ := p.coord.surjective n
  have he : ((splitScale F (Real.log 2 / 2) : F) ^ 2 * x) = x + x := by
    change (↑(Real.exp (Real.log 2 / 2)) : F) ^ 2 * x = _
    rw [← RCLike.ofReal_pow, sq, ← Real.exp_add, add_halves, Real.exp_log (by norm_num),
      RCLike.ofReal_ofNat, two_mul]
  apply Subtype.ext
  rw [P.coe_nilradicalLeviConj, ← p.diagonal, ← p.add, p.coe_coord, ← map_mul,
    SL2.root_action, map_mul, mul_inv_cancel_right, he, p.coe_coord]

private theorem exp_double (Y : P.nilradical) :
    P.nilradicalExpHomeomorph ((2 : ℝ) • Y) =
      P.nilradicalExpHomeomorph Y * P.nilradicalExpHomeomorph Y := by
  have hl : P.nilradical ≤ R.lieAlgebra.toSubmodule := by
    rw [P.nilradical_eq_lieAlgebra_inf_contractionSpace]
    exact inf_le_left
  have hy : (Y : 𝔸) ∈ R.lieAlgebra := hl Y.property
  apply Subtype.ext
  change R.exp ((2 : ℝ) • (⟨Y, hy⟩ : R.lieAlgebra)) = R.exp ⟨Y, hy⟩ * R.exp ⟨Y, hy⟩
  rw [← one_add_one_eq_two, R.exp_add_smul, one_smul]

/-- The diagonal generator evaluates to two on every positive restricted root. -/
theorem eval {β : Module.Dual ℝ P.splitPart} (hβ : β ∈ P.positiveRoots) : β p.H = 2 := by
  obtain ⟨Y, hY, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ.1.2
  let Z : P.nilradical := ⟨Y, P.rootSpace_le_nilradical hβ hY⟩
  let X := (Real.log 2 / 2) • p.H
  have hz : P.nilradicalLeviAd (P.splitPartExp X) Z = (2 : ℝ) • Z := by
    apply P.nilradicalExpHomeomorph.injective
    rw [P.nilradicalExpHomeomorph_nilradicalLeviAd, exp_double]
    exact p.square (P.nilradicalExpHomeomorph Z)
  have he : R.ad (P.splitPartExp X : G) Y = (2 : ℝ) • Y := by
    rw [R.ad_apply]
    exact congrArg (fun z : P.nilradical => (z : 𝔸)) hz
  rw [P.ad_splitPartExp_of_mem_rootSpace X hY] at he
  have ha : Real.exp (β X) = 2 := smul_left_injective ℝ hn he
  have hb := congrArg Real.log ha
  rw [Real.log_exp, show X = (Real.log 2 / 2) • p.H from rfl, map_smul, smul_eq_mul] at hb
  apply mul_left_cancel₀ (half_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))).ne'
  rw [hb, div_mul_cancel₀ _ (by norm_num)]

include p in
theorem simple {β : Module.Dual ℝ P.splitPart} (hβ : β ∈ P.positiveRoots) :
    β ∈ P.simpleRestrictedRoots := by
  refine ⟨hβ, ?_⟩
  intro γ hγ δ hδ he
  have h := p.eval hβ
  rw [he, LinearMap.add_apply, p.eval hγ, p.eval hδ] at h
  norm_num at h

/-- The positive root selected by the trace-dual condition on the split generator. -/
def root : Module.Dual ℝ P.splitPart := p.positive.choose

theorem root_positive : p.root ∈ P.positiveRoots := p.positive.choose_spec.1

theorem unique (hP : P.IsMinimal) {β : Module.Dual ℝ P.splitPart}
    (hβ : β ∈ P.positiveRoots) : p.root = β := by
  obtain ⟨A, hA, r, hr, he⟩ := p.positive.choose_spec.2
  by_contra hne
  have h := P.simpleRestrictedRoot_apply_traceDual_nonpos hP (p.simple p.root_positive)
    (p.simple hβ) hne hA
  have ht := p.eval hβ
  rw [he, map_smul, smul_eq_mul] at ht
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hr.le h)) (ht.symm ▸ by norm_num)

theorem rootSpace_eq (hP : P.IsMinimal) : P.rootSpace p.root = P.nilradical := by
  refine le_antisymm (P.rootSpace_le_nilradical p.root_positive) ?_
  unfold ParabolicPair.nilradical
  refine iSup₂_le fun β hβ => ?_
  rw [p.unique hP hβ]

theorem opposite_rootSpace_eq (hP : P.IsMinimal) :
    P.rootSpace (-p.root) = P.oppositePair.nilradical := by
  have hn : -p.root ∈ P.oppositePair.positiveRoots := by
    rw [P.positiveRoots_oppositePair]
    exact ⟨_, p.root_positive, rfl⟩
  refine le_antisymm (P.oppositePair.rootSpace_le_nilradical hn) ?_
  unfold ParabolicPair.nilradical
  refine iSup₂_le fun β hβ => ?_
  rw [P.positiveRoots_oppositePair] at hβ
  obtain ⟨α, hα, rfl⟩ := hβ
  rw [p.unique hP hα]
  exact le_rfl

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical
