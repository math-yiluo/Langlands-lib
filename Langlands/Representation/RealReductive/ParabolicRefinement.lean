import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicOpenChamber
import Langlands.Representation.RealReductive.MinimalParabolicPairExistence
import Langlands.Representation.RealReductive.ZeroLeviMinimalPair

/-! # Refining a parabolic pair inside its zero Levi -/

set_option autoImplicit false

noncomputable section

open Filter Module
open scoped Topology

namespace Langlands.RealReductive

open private exists_regular_in_splitSubmodule from
  Langlands.Representation.RealReductive.MinimalParabolicPairExistence

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi)

private theorem splitPart_le_zeroLevi (X : 𝔸) (hX : X ∈ Q.splitPart) :
    X ∈ P.leviLie ∧ P.splitProj X = 0 :=
  P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp (Q.splitPart_le hX)

private theorem commute_refinementSplit {X : 𝔸} (hX : X ∈ Q.splitPart)
    {Y : 𝔸} (hY : Y ∈ P.splitPart) : Commute X Y :=
  (P.mem_leviLie.mp (P.splitPart_le_zeroLevi Q X hX).1).2 Y hY

private theorem commute_sup_of_commute {X : 𝔸}
    (hQ : ∀ Y ∈ Q.splitPart, Commute X Y)
    (hP : ∀ Y ∈ P.splitPart, Commute X Y) :
    ∀ Y ∈ Q.splitPart ⊔ P.splitPart, Commute X Y := by
  intro Y hY
  obtain ⟨YQ, hYQ, YP, hYP, rfl⟩ := Submodule.mem_sup.mp hY
  exact (hQ YQ hYQ).add_right (hP YP hYP)

private theorem commute_refinementSplit_of_mem (X Y : 𝔸)
    (hX : X ∈ Q.splitPart ⊔ P.splitPart) (hY : Y ∈ Q.splitPart ⊔ P.splitPart) :
    Commute X Y := by
  obtain ⟨XQ, hXQ, XP, hXP, rfl⟩ := Submodule.mem_sup.mp hX
  refine (P.commute_sup_of_commute Q (fun Y hY => Q.commute _ hXQ Y hY)
    (fun Y hY => P.commute_refinementSplit Q hXQ hY) Y hY).add_left ?_
  exact P.commute_sup_of_commute Q (fun Y hY => (P.commute_refinementSplit Q hY hXP).symm)
    (fun Y hY => P.commute _ hXP Y hY) Y hY

private theorem dagger_eq_refinementSplit (X : 𝔸) (hX : X ∈ Q.splitPart ⊔ P.splitPart) :
    R.dagger X = X := by
  obtain ⟨XQ, hXQ, XP, hXP, rfl⟩ := Submodule.mem_sup.mp hX
  rw [R.dagger.apply_add, ← P.zeroLevi_dagger, Q.dagger_eq _ hXQ,
    P.zeroLevi_dagger, P.dagger_eq _ hXP]

private theorem mem_refinementSplit_of_commute_centralizer {X : 𝔸}
    (hX : X ∈ R.lieAlgebra) (hfix : R.dagger X = X)
    (hcenter : ∀ Y ∈ R.lieAlgebra, (∀ H ∈ Q.splitPart ⊔ P.splitPart, Commute H Y) → Commute X Y) :
    X ∈ Q.splitPart ⊔ P.splitPart := by
  have hXP (H : 𝔸) (hH : H ∈ P.splitPart) : Commute X H :=
    hcenter H (P.splitPart_le hH) fun Y hY =>
      P.commute_refinementSplit_of_mem Q Y H hY (Submodule.mem_sup_right hH)
  let Z := X - P.splitProj X
  have hproj := P.splitProj_mem X
  have hZ : Z ∈ P.zeroLevi.lieAlgebra :=
    P.mem_zeroLevi_lieAlgebra.mpr (P.sub_splitProj_mem_zeroLeviLieAlgebra (P.mem_leviLie.mpr ⟨hX, hXP⟩))
  have hZfix : P.zeroLevi.dagger Z = Z := by
    rw [P.zeroLevi_dagger, show Z = X - P.splitProj X from rfl, map_sub, hfix,
      P.dagger_eq _ hproj]
  have hZsplit : Z ∈ Q.splitPart := by
    refine Q.mem_splitPart Z hZ hZfix fun Y hY hYQ => ?_
    have hYlevi := P.mem_leviLie.mp (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hY).1
    have hYsup := P.commute_sup_of_commute Q (fun H hH => (hYQ H hH).symm) hYlevi.2
    exact (hcenter Y hYlevi.1 (fun H hH => (hYsup H hH).symm)).sub_left (hYlevi.2 _ hproj).symm
  exact Submodule.mem_sup.mpr ⟨Z, hZsplit, P.splitProj X, hproj, sub_add_cancel _ _⟩

private def splitRefinement : ParabolicPair R := by
  let a := Q.splitPart ⊔ P.splitPart
  have h := exists_regular_in_splitSubmodule R a (P.dagger_eq_refinementSplit Q)
    (fun X hX Y hY => P.commute_refinementSplit_of_mem Q X Y hX hY)
  exact
    { splitPart := a
      splitPart_le := sup_le (fun _ hX => (P.mem_leviLie.mp (P.splitPart_le_zeroLevi Q _ hX).1).1)
        P.splitPart_le
      dagger_eq := P.dagger_eq_refinementSplit Q
      commute := fun X hX Y hY => P.commute_refinementSplit_of_mem Q X Y hX hY
      mem_splitPart := fun _ hX hd hc => P.mem_refinementSplit_of_commute_centralizer Q hX hd hc
      regular := h.choose
      regular_mem := h.choose_spec.1
      regular_spec := fun Y _ hY => h.choose_spec.2 Y hY }

private theorem exists_small_splitPerturbation (S : ParabolicPair R) (H K : S.splitPart) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ α : Module.Dual ℝ S.splitPart, S.rootSpace α ≠ ⊥ →
      (α (H + ε • K) = 0 ↔ α H = 0 ∧ α K = 0) ∧
      (0 < α (H + ε • K) ↔ 0 < α H ∨ α H = 0 ∧ 0 < α K) := by
  let T := {α | S.rootSpace α ≠ ⊥ ∧ α H ≠ 0}
  have hT : T.Finite := S.finite_rootSpace_ne_bot.subset fun _ hα => hα.1
  let O : Set ℝ := ⋂ α ∈ T, {t | 0 < α H * (α H + t * α K)}
  have hO : IsOpen O := by
    apply hT.isOpen_biInter
    intro α _
    exact isOpen_lt continuous_const
      (continuous_const.mul (continuous_const.add (continuous_id.mul continuous_const)))
  have h₀ : (0 : ℝ) ∈ O := by
    refine Set.mem_iInter₂.mpr fun α hα => ?_
    change 0 < α H * (α H + 0 * α K)
    rw [zero_mul, add_zero]
    exact mul_self_pos.mpr hα.2
  obtain ⟨ε, hεO, hε⟩ := Filter.nonempty_of_mem
    (inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds h₀))
      (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[Set.Ioi 0] 0))
  change 0 < ε at hε
  refine ⟨ε, hε, fun α hα => ?_⟩
  rw [map_add, map_smul, smul_eq_mul]
  by_cases hz : α H = 0
  · simp [hz, hε.ne', mul_pos_iff_of_pos_left hε]
  · have hpos : 0 < α H * (α H + ε * α K) := Set.mem_iInter₂.mp hεO α ⟨hα, hz⟩
    rcases mul_pos_iff.mp hpos with ⟨h, h'⟩ | ⟨h, h'⟩
    · simp [h, h', hz, h'.ne']
    · simp [h.not_gt, h'.not_gt, hz, h'.ne]

private def refinementSplitInclusion (X : Q.splitPart) (Y : P.splitPart) :
    (P.splitRefinement Q).splitPart :=
  ⟨(X : 𝔸) + Y, Submodule.mem_sup.mpr ⟨X, X.2, Y, Y.2, rfl⟩⟩

private theorem exists_refinementRegular :
    ∃ L : (P.splitRefinement Q).splitPart,
      (∀ X ∈ R.lieAlgebra, Commute (L : 𝔸) X →
        ∀ H ∈ (P.splitRefinement Q).splitPart, Commute H X) ∧
      ∀ α : Module.Dual ℝ (P.splitRefinement Q).splitPart,
        (P.splitRefinement Q).rootSpace α ≠ ⊥ →
        (0 < α L ↔ 0 < α (P.refinementSplitInclusion Q 0 P.regularElement) ∨
          α (P.refinementSplitInclusion Q 0 P.regularElement) = 0 ∧
            0 < α (P.refinementSplitInclusion Q Q.regularElement 0)) := by
  let S := P.splitRefinement Q
  let H := P.refinementSplitInclusion Q 0 P.regularElement
  let K := P.refinementSplitInclusion Q Q.regularElement 0
  obtain ⟨ε, _, hε⟩ := exists_small_splitPerturbation S H K
  let L := H + ε • K
  refine ⟨L, ?_, fun α hα => (hε α hα).2⟩
  intro X hX hXL T hT
  have hXW : X ∈ ⨆ (α : Module.Dual ℝ S.splitPart) (_ : α L = 0), S.rootSpace α := by
    rw [← S.lieAdEigenspace_eq_iSup_rootSpace]
    refine ⟨hX, Module.End.mem_eigenspace_iff.mpr ?_⟩
    rw [adOp_apply, hXL.eq, sub_self, zero_smul]
  have hle : (⨆ (α : Module.Dual ℝ S.splitPart) (_ : α L = 0), S.rootSpace α) ≤
      LinearMap.ker (adOp T) := by
    refine iSup₂_le fun α hα => ?_
    by_cases hbot : S.rootSpace α = ⊥
    · rw [hbot]
      exact bot_le
    obtain ⟨hαH, hαK⟩ := (hε α hbot).1.mp hα
    intro Y hY
    obtain ⟨hYg, hYα⟩ := S.mem_rootSpace.mp hY
    have hYH : Commute P.regular Y := by
      apply sub_eq_zero.mp
      have h := hYα H
      rw [hαH, zero_smul] at h
      simpa [H, refinementSplitInclusion, regularElement] using h
    have hYK : Commute Q.regular Y := by
      apply sub_eq_zero.mp
      have h := hYα K
      rw [hαK, zero_smul] at h
      simpa [K, refinementSplitInclusion, regularElement] using h
    have hYP (A : 𝔸) (hA : A ∈ P.splitPart) : Commute A Y := P.regular_spec Y hYg hYH A hA
    let Z := Y - P.splitProj Y
    have hZ : Z ∈ P.zeroLevi.lieAlgebra :=
      P.mem_zeroLevi_lieAlgebra.mpr
        (P.sub_splitProj_mem_zeroLeviLieAlgebra (P.mem_leviLie.mpr ⟨hYg, fun A hA => (hYP A hA).symm⟩))
    have hZK : Commute Q.regular Z :=
      hYK.sub_right (P.commute_refinementSplit Q Q.regular_mem (P.splitProj_mem Y))
    have hYQ (A : 𝔸) (hA : A ∈ Q.splitPart) : Commute A Y := by
      have h := (show Commute A Z from Q.regular_spec Z hZ hZK A hA).add_right
        (P.commute_refinementSplit Q hA (P.splitProj_mem Y))
      simpa only [Z, sub_add_cancel] using h
    have hTY := P.commute_sup_of_commute Q (fun A hA => (hYQ A hA).symm)
      (fun A hA => (hYP A hA).symm) T hT
    exact LinearMap.mem_ker.mpr (by rw [adOp_apply, hTY.eq, sub_self])
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hle hXW))

/-- Refining `P` by a pair `Q` in its zero Levi adds the split components
and chooses the regular element with lexicographic signs. -/
def refinement : ParabolicPair R :=
  { P.splitRefinement Q with
    regular := (P.exists_refinementRegular Q).choose
    regular_mem := (P.exists_refinementRegular Q).choose.2
    regular_spec := (P.exists_refinementRegular Q).choose_spec.1 }

theorem refinement_splitPart : (P.refinement Q).splitPart = Q.splitPart ⊔ P.splitPart :=
  rfl

/-- The split component of the refinement is the sum of the two split components. -/
def refinementSplitEquiv : (Q.splitPart × P.splitPart) ≃ₗ[ℝ] (P.refinement Q).splitPart := by
  let e : (Q.splitPart × P.splitPart) →ₗ[ℝ] (P.refinement Q).splitPart :=
    (Q.splitPart.subtype.coprod P.splitPart.subtype).codRestrict _
      (fun XY => (P.refinementSplitInclusion Q XY.1 XY.2).2)
  apply LinearEquiv.ofBijective e
  constructor
  · apply (injective_iff_map_eq_zero e).mpr
    rintro ⟨X, Y⟩ h
    have hxy : (X : 𝔸) + Y = 0 := congrArg Subtype.val h
    have hY : (Y : 𝔸) = 0 := by
      have hproj := congrArg P.splitProj hxy
      simpa only [map_add, map_zero, (P.splitPart_le_zeroLevi Q X X.2).2,
        P.splitProj_of_mem Y.2, zero_add] using hproj
    change (X, Y) = (0, 0)
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext hY)
    change (X : 𝔸) = 0
    simpa only [hY, add_zero] using hxy
  · rintro ⟨Z, hZ⟩
    obtain ⟨X, hX, Y, hY, rfl⟩ := Submodule.mem_sup.mp hZ
    exact ⟨(⟨X, hX⟩, ⟨Y, hY⟩), rfl⟩

@[simp] theorem coe_refinementSplitEquiv (X : Q.splitPart) (Y : P.splitPart) :
    (P.refinementSplitEquiv Q (X, Y) : 𝔸) = (X : 𝔸) + (Y : 𝔸) :=
  rfl

theorem pos_regularElement_refinement_iff
    {α : Module.Dual ℝ (P.refinement Q).splitPart} (hα : (P.refinement Q).rootSpace α ≠ ⊥) :
    0 < α (P.refinement Q).regularElement ↔
      0 < α (P.refinementSplitEquiv Q (0, P.regularElement)) ∨
      α (P.refinementSplitEquiv Q (0, P.regularElement)) = 0 ∧
        0 < α (P.refinementSplitEquiv Q (Q.regularElement, 0)) :=
  (P.exists_refinementRegular Q).choose_spec.2 α hα

end ParabolicPair

end Langlands.RealReductive
