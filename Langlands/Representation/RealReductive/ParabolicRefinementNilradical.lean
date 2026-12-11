import Langlands.Representation.RealReductive.ParabolicRefinement
import Langlands.Representation.RealReductive.ParabolicNilradicalExpChart

/-! # The nilradical of a parabolic refinement -/

set_option autoImplicit false

noncomputable section

open Filter Module
open scoped Pointwise Topology

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

open private traceForm_eq_zero_of_mem_rootSpace from
  Langlands.Representation.RealReductive.ZeroLeviMinimalPair

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

namespace ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi)

private theorem nilradical_le_lieAlgebra : P.nilradical ≤ R.lieAlgebra.toSubmodule :=
  iSup₂_le fun _ _ _ h => (P.mem_rootSpace.mp h).1

private abbrev outerRegular : (P.refinement Q).splitPart :=
  P.refinementSplitEquiv Q (0, P.regularElement)

private abbrev innerRegular : (P.refinement Q).splitPart :=
  P.refinementSplitEquiv Q (Q.regularElement, 0)

private theorem nilradical_eq_iSup_refinement_rootSpace :
    P.nilradical = ⨆ (α : Module.Dual ℝ (P.refinement Q).splitPart)
      (_ : 0 < α (P.outerRegular Q)), (P.refinement Q).rootSpace α := by
  rw [P.nilradical_eq_positiveLieAdEigenspaces_of_openChamber (fun _ hα => hα.2),
    ← (P.refinement Q).iSup_positiveLieAdEigenspace_eq (P.outerRegular Q)]
  simp [outerRegular, regularElement]

private theorem rootSpace_refinement_le_inner_nilradical
    {α : Module.Dual ℝ (P.refinement Q).splitPart} (hα : (P.refinement Q).rootSpace α ≠ ⊥)
    (hP : α (P.outerRegular Q) = 0) (hQ : 0 < α (P.innerRegular Q)) :
    (P.refinement Q).rootSpace α ≤ Q.nilradical := by
  let e := P.refinementSplitEquiv Q
  let β := α.comp (e.toLinearMap.comp (LinearMap.inl ℝ Q.splitPart P.splitPart))
  have hβ : 0 < β Q.regularElement := hQ
  have hβ₀ : β ≠ 0 := by
    intro hz
    rw [hz, LinearMap.zero_apply] at hβ
    exact lt_irrefl _ hβ
  have hα₀ : α ≠ 0 := by
    intro hz
    rw [hz, LinearMap.zero_apply] at hQ
    exact lt_irrefl _ hQ
  have hle : (P.refinement Q).rootSpace α ≤ Q.rootSpace β := by
    intro X hX
    obtain ⟨hXg, hXα⟩ := (P.refinement Q).mem_rootSpace.mp hX
    have hXH := hXα (P.outerRegular Q)
    rw [hP, zero_smul] at hXH
    have hc : P.regular * X = X * P.regular := by
      simpa [outerRegular, regularElement] using sub_eq_zero.mp hXH
    have hXm : X ∈ P.zeroLevi.lieAlgebra := by
      refine P.mem_zeroLevi_lieAlgebra.mpr ⟨hXg, (P.mem_zeroLeviLieAlgebra _).mpr fun Y hY => ?_⟩
      refine ⟨(P.regular_spec X hXg hc Y hY).symm, ?_⟩
      simpa [e] using traceForm_eq_zero_of_mem_rootSpace (P.refinement Q) hα₀ hX
        (e (0, ⟨Y, hY⟩))
    refine Q.mem_rootSpace.mpr ⟨hXm, fun H => ?_⟩
    simpa [e, β] using hXα (e (H, 0))
  exact hle.trans (le_iSup₂ (f := fun β (_ : β ∈ Q.positiveRoots) => Q.rootSpace β) β
    ⟨⟨hβ₀, fun h => hα (le_bot_iff.mp (h ▸ hle))⟩, hβ⟩)

private theorem inner_nilradical_le_refinement :
    Q.nilradical ≤ (P.refinement Q).nilradical := by
  refine iSup₂_le fun β hβ => ?_
  let e := P.refinementSplitEquiv Q
  let α := β.comp ((LinearMap.fst ℝ Q.splitPart P.splitPart).comp e.symm.toLinearMap)
  have hle : Q.rootSpace β ≤ (P.refinement Q).rootSpace α := by
    intro X hX
    obtain ⟨hXm, hXβ⟩ := Q.mem_rootSpace.mp hX
    have hXl := (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hXm).1
    refine (P.refinement Q).mem_rootSpace.mpr ⟨hXl.1, fun H => ?_⟩
    obtain ⟨⟨Y, Z⟩, rfl⟩ := e.surjective H
    simp only [α, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LinearMap.fst_apply, e, P.coe_refinementSplitEquiv]
    rw [add_mul, mul_add, (hXl.2 Z Z.2).eq]
    rw [← hXβ Y]
    abel
  have hαH : α (P.outerRegular Q) = 0 := by simp [α, outerRegular, e]
  have hαK : 0 < α (P.innerRegular Q) := by simpa [α, innerRegular, e] using hβ.2
  have hα : (P.refinement Q).rootSpace α ≠ ⊥ := fun h =>
    hβ.1.2 (le_bot_iff.mp (h ▸ hle))
  have hαpos := (P.pos_regularElement_refinement_iff Q hα).mpr (Or.inr ⟨hαH, hαK⟩)
  have hα₀ : α ≠ 0 := fun h => by
    rw [h, LinearMap.zero_apply] at hαpos
    exact lt_irrefl _ hαpos
  exact hle.trans (le_iSup₂ (f := fun α (_ : α ∈ (P.refinement Q).positiveRoots) =>
    (P.refinement Q).rootSpace α) α ⟨⟨hα₀, hα⟩, hαpos⟩)

theorem refinement_nilradical : (P.refinement Q).nilradical = Q.nilradical ⊔ P.nilradical := by
  refine le_antisymm (iSup₂_le fun α hα => ?_)
    (sup_le (P.inner_nilradical_le_refinement Q) ?_)
  · rcases (P.pos_regularElement_refinement_iff Q hα.1.2).mp hα.2 with hP | ⟨hP, hQ⟩
    · apply le_sup_of_le_right
      rw [P.nilradical_eq_iSup_refinement_rootSpace Q]
      exact le_iSup₂ (f := fun β (_ : 0 < β (P.outerRegular Q)) => (P.refinement Q).rootSpace β) α hP
    · exact le_sup_of_le_left (P.rootSpace_refinement_le_inner_nilradical Q hα.1.2 hP hQ)
  · rw [P.nilradical_eq_iSup_refinement_rootSpace Q]
    refine iSup₂_le fun α hα => ?_
    by_cases hbot : (P.refinement Q).rootSpace α = ⊥
    · rw [hbot]
      exact bot_le
    have hpos := (P.pos_regularElement_refinement_iff Q hbot).mpr (Or.inl hα)
    have hα₀ : α ≠ 0 := fun h => by
      rw [h, LinearMap.zero_apply] at hpos
      exact lt_irrefl _ hpos
    exact le_iSup₂ (f := fun α (_ : α ∈ (P.refinement Q).positiveRoots) =>
      (P.refinement Q).rootSpace α) α ⟨⟨hα₀, hbot⟩, hpos⟩

private theorem disjoint_inner_outer_nilradical : Disjoint Q.nilradical P.nilradical := by
  refine ((P.iSupIndep_rootSpace) 0).mono ?_ ?_
  · intro X hX
    have h := (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp (Q.nilradical_le_lieAlgebra hX)).1
    refine P.mem_rootSpace.mpr ⟨h.1, fun H => ?_⟩
    rw [← (h.2 H H.2).eq, sub_self, LinearMap.zero_apply, zero_smul]
  · exact iSup₂_le fun α hα => le_iSup₂ (f := fun α (_ : α ≠ 0) => P.rootSpace α) α hα.1.1

/-- Addition identifies the two nilradical Lie algebras with the nilradical of the refinement. -/
def refinementNilradicalEquiv : (Q.nilradical × P.nilradical) ≃ₗ[ℝ] (P.refinement Q).nilradical := by
  let e : (Q.nilradical × P.nilradical) →ₗ[ℝ] (P.refinement Q).nilradical :=
    (Q.nilradical.subtype.coprod P.nilradical.subtype).codRestrict _ (fun X => by
      rw [P.refinement_nilradical Q]
      exact Submodule.mem_sup.mpr ⟨X.1, X.1.2, X.2, X.2.2, rfl⟩)
  apply LinearEquiv.ofBijective e
  constructor
  · apply (injective_iff_map_eq_zero e).mpr
    rintro ⟨X, Y⟩ h
    have hXY : (X : 𝔸) + Y = 0 := congrArg Subtype.val h
    have hXP : (X : 𝔸) ∈ P.nilradical := by
      rw [eq_neg_of_add_eq_zero_left hXY]
      exact P.nilradical.neg_mem Y.2
    have hX := Submodule.disjoint_def.mp (P.disjoint_inner_outer_nilradical Q) X X.2 hXP
    have hY : (Y : 𝔸) = 0 := by simpa only [hX, zero_add] using hXY
    change (X, Y) = (0, 0)
    exact Prod.ext (Subtype.ext hX) (Subtype.ext hY)
  · rintro ⟨Z, hZ⟩
    rw [P.refinement_nilradical Q] at hZ
    obtain ⟨X, hX, Y, hY, rfl⟩ := Submodule.mem_sup.mp hZ
    exact ⟨(⟨X, hX⟩, ⟨Y, hY⟩), rfl⟩

@[simp] theorem coe_refinementNilradicalEquiv (X : Q.nilradical) (Y : P.nilradical) :
    (P.refinementNilradicalEquiv Q (X, Y) : 𝔸) = (X : 𝔸) + (Y : 𝔸) :=
  rfl

private theorem mem_nilradicalSubgroup_of_expUnit
    (X : P.nilradical) {g : G} (hg : R.toUnits g = expUnit 𝔸 (X : 𝔸)) :
    g ∈ P.nilradicalSubgroup := by
  have he : g = (P.nilradicalExpHomeomorph X : G) :=
    R.toUnits_injective (hg.trans (P.toUnits_nilradicalExpHomeomorph X).symm)
  rw [he]
  exact (P.nilradicalExpHomeomorph X).2

private theorem tendsto_refinement_conjugation (X : Q.nilradical) (Y : P.nilradical) :
    Tendsto (fun n : ℕ => MulAut.conj (P.regularUnit ^ n)⁻¹ (expUnit 𝔸 ((X : 𝔸) + Y)))
      atTop (𝓝 (expUnit 𝔸 (X : 𝔸))) := by
  have hx : (X : 𝔸) ∈ P.zeroLevi.lieAlgebra := Q.nilradical_le_lieAlgebra X.2
  have hcomm : Commute (P.regularUnit : 𝔸) (X : 𝔸) := by
    change Commute (expUnit 𝔸 P.regular : 𝔸) (X : 𝔸)
    rw [coe_expUnit]
    exact ((P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hx).1.2 _ P.regular_mem).symm.exp_left
  have hfix (n : ℕ) : unitConjugation (P.regularUnit ^ n)⁻¹ (X : 𝔸) = X := by
    apply unitConjugation_eq_self
    exact (by simpa only [Units.val_pow_eq_pow_val] using hcomm.pow_left n :
      Commute ((P.regularUnit ^ n : 𝔸ˣ) : 𝔸) (X : 𝔸)).units_inv_left
  simp_rw [← expUnit_unitConjugation, map_add, hfix]
  apply (continuous_expUnit 𝔸).continuousAt.tendsto.comp
  simpa only [add_zero] using
    (mem_contractionSpace.mp (P.nilradical_le_contractionSpace Y.2)).const_add (X : 𝔸)

theorem refinement_nilradicalSubgroup :
    ((P.refinement Q).nilradicalSubgroup : Set G) =
      (Q.nilradicalSubgroup.map P.zeroLeviSubgroup.subtype : Set G) * (P.nilradicalSubgroup : Set G) := by
  let S := P.refinement Q
  ext g
  constructor
  · intro hg
    let Z := S.nilradicalExpHomeomorph.symm ⟨g, hg⟩
    obtain ⟨⟨X, Y⟩, hXY⟩ := (P.refinementNilradicalEquiv Q).surjective Z
    let q := Q.nilradicalExpHomeomorph X
    have hq : R.toUnits (q.val : G) = expUnit 𝔸 (X : 𝔸) :=
      Q.toUnits_nilradicalExpHomeomorph X
    have hZ : (S.nilradicalExpHomeomorph Z : G) = g :=
      congrArg Subtype.val (S.nilradicalExpHomeomorph.apply_symm_apply ⟨g, hg⟩)
    have he : R.toUnits g = expUnit 𝔸 ((X : 𝔸) + Y) := by
      rw [← hZ, S.toUnits_nilradicalExpHomeomorph, ← hXY, P.coe_refinementNilradicalEquiv]
    have hprod : (q.val : G)⁻¹ * g ∈ P.nilradicalSubgroup := by
      apply P.toUnits_mem_contractUnits_iff.mp
      change R.toUnits ((q.val : G)⁻¹ * g) ∈ contractionSubgroup R.toUnits.range P.regularUnit
      refine mem_contractionSubgroup.mpr ⟨⟨_, rfl⟩, ?_⟩
      have h := P.tendsto_refinement_conjugation Q X Y
      have hfix (n : ℕ) :
          MulAut.conj (P.regularUnit ^ n)⁻¹ (R.toUnits (q.val : G)) = R.toUnits (q.val : G) := by
        have hcomm : Commute (R.toUnits (q.val : G) : 𝔸) (P.regularUnit : 𝔸) := by
          rw [hq]
          change Commute (NormedSpace.exp (X : 𝔸)) (NormedSpace.exp P.regular)
          exact (((P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp
            (Q.nilradical_le_lieAlgebra X.2)).1.2 _ P.regular_mem).exp_left).exp_right
        have hu : Commute (R.toUnits (q.val : G)) P.regularUnit := Units.ext hcomm.eq
        rw [MulAut.conj_apply, (hu.pow_right n).inv_right.symm.eq, mul_assoc, inv_inv,
          inv_mul_cancel, mul_one]
      have hf : Tendsto (fun n : ℕ => (R.toUnits (q.val : G))⁻¹ *
          MulAut.conj (P.regularUnit ^ n)⁻¹ (expUnit 𝔸 ((X : 𝔸) + Y)))
          atTop (𝓝 1) := by
        have hconst : Tendsto (fun _ : ℕ => (R.toUnits (q.val : G))⁻¹) atTop
            (𝓝 (R.toUnits (q.val : G))⁻¹) := tendsto_const_nhds
        simpa only [← hq, inv_mul_cancel] using hconst.mul h
      simp_rw [R.toUnits.map_mul, R.toUnits.map_inv, MulEquiv.map_mul, MulEquiv.map_inv, hfix, he]
      exact hf
    exact Set.mem_mul.mpr ⟨_, Subgroup.mem_map.mpr ⟨q.val, q.2, rfl⟩,
      _, hprod, mul_inv_cancel_left _ _⟩
  · rintro ⟨_, ⟨q, hq, rfl⟩, n, hn, rfl⟩
    refine S.nilradicalSubgroup.mul_mem ?_ ?_
    · let X := Q.nilradicalExpHomeomorph.symm ⟨q, hq⟩
      have hXS : (X : 𝔸) ∈ S.nilradical := by
        rw [P.refinement_nilradical Q]
        exact Submodule.mem_sup_left X.2
      apply S.mem_nilradicalSubgroup_of_expUnit ⟨X, hXS⟩
      change P.zeroLevi.toUnits q = expUnit 𝔸 (X : 𝔸)
      rw [← Q.toUnits_nilradicalExpHomeomorph X, Q.nilradicalExpHomeomorph.apply_symm_apply]
    · let Y := P.nilradicalExpHomeomorph.symm ⟨n, hn⟩
      have hYS : (Y : 𝔸) ∈ S.nilradical := by
        rw [P.refinement_nilradical Q]
        exact Submodule.mem_sup_right Y.2
      apply S.mem_nilradicalSubgroup_of_expUnit ⟨Y, hYS⟩
      change R.toUnits n = expUnit 𝔸 (Y : 𝔸)
      rw [← P.toUnits_nilradicalExpHomeomorph Y, P.nilradicalExpHomeomorph.apply_symm_apply]

end ParabolicPair

end Langlands.RealReductive
