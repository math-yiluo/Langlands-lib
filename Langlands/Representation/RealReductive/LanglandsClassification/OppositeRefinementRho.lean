import Langlands.Representation.RealReductive.LanglandsClassification.OppositeRefinementSplit
import Langlands.Representation.RealReductive.ParabolicCompactLevi
import Langlands.Representation.RealReductive.ParabolicNilradicalTrace

/-! # The half sum of roots under minimal refinement -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup
open private adOp_mapsTo_nilradical leviNilradicalTrace_split nilradical_le_lieAlgebra from
  Langlands.Representation.RealReductive.ParabolicNilradicalTrace

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P S : ParabolicPair R}
  (h : P.IsMinimalRefinement S)

local notation "T" => zeroLeviRefinement h

private theorem rootSpace_le_restriction (α : Module.Dual ℝ S.splitPart) :
    S.rootSpace α ≤ P.rootSpace (α.comp (Submodule.inclusion h.2.1)) := by
  intro Y hY
  have hy := S.mem_rootSpace.mp hY
  exact P.mem_rootSpace.mpr ⟨hy.1, fun X => hy.2 (Submodule.inclusion h.2.1 X)⟩

/-- A positive root of a minimal refinement restricts to zero or to a positive
 root of the original parabolic pair. -/
theorem restrict_positiveRoot_refinement {α : Module.Dual ℝ S.splitPart} (hα : α ∈ S.positiveRoots) :
    α.comp (Submodule.inclusion h.2.1) = 0 ∨
      α.comp (Submodule.inclusion h.2.1) ∈ P.positiveRoots := by
  let β := α.comp (Submodule.inclusion h.2.1)
  change β = 0 ∨ β ∈ P.positiveRoots
  by_cases hb : β = 0
  · exact Or.inl hb
  obtain ⟨Y, hY, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.1.2
  have hYP : Y ∈ P.rootSpace β := rootSpace_le_restriction h α hY
  have hβ : P.IsRoot β := ⟨hb, fun hz => hn (by simpa only [hz, Submodule.mem_bot] using hYP)⟩
  rcases lt_or_gt_of_ne (P.isRoot_apply_regularElement_ne_zero hβ) with hneg | hpos
  · have hβ' : -β ∈ P.positiveRoots :=
      ⟨P.isRoot_neg hβ, by simpa only [LinearMap.neg_apply, neg_pos] using hneg⟩
    have hα' : -α ∉ S.positiveRoots := fun hp => by
      have hw := hp.2
      rw [LinearMap.neg_apply] at hw
      exact (not_lt_of_ge hα.2.le) (neg_pos.mp hw)
    have hds := S.iSupIndep_rootSpace.disjoint_biSup hα'
    have hz : R.dagger Y = 0 := Submodule.disjoint_def.mp hds _ (S.dagger_mem_rootSpace hY)
      (h.2.2 (P.rootSpace_le_nilradical hβ' (P.dagger_mem_rootSpace hYP)))
    have hY₀ := congrArg R.dagger hz
    change R.dagger (R.dagger Y) = R.dagger.linear 0 at hY₀
    rw [R.dagger.apply_apply, map_zero] at hY₀
    exact (hn hY₀).elim
  · exact Or.inr ⟨hβ, hpos⟩

private theorem splitProj_eq_zero_of_refinement_root (h : P.IsMinimalRefinement S)
    {α : Module.Dual ℝ S.splitPart}
    (hα : α ∈ S.positiveRoots) {Y : 𝔸} (hY : Y ∈ S.rootSpace α) : P.splitProj Y = 0 := by
  let B := involutionTraceForm R.dagger
  let A := adOp S.regular
  have hsym (v w : 𝔸) : B (A v) w = B v (A w) := by
    change involutionTraceForm R.dagger (S.regular * v - v * S.regular) w =
      involutionTraceForm R.dagger v (S.regular * w - w * S.regular)
    rw [map_sub, map_sub, LinearMap.sub_apply, involutionTraceForm_mul_left,
      involutionTraceForm_mul_right, S.dagger_regular]
  have he (H : 𝔸) (hH : H ∈ P.splitPart) : B Y H = 0 := by
    have hWeight := hsym Y H
    have hAY : A Y = α S.regularElement • Y := (S.mem_rootSpace.mp hY).2 S.regularElement
    have hAH : A H = 0 := sub_eq_zero.mpr (S.commute _ S.regular_mem _ (h.2.1 hH))
    rw [hAY, hAH, map_smul, LinearMap.smul_apply, smul_eq_mul, map_zero] at hWeight
    exact (mul_eq_zero.mp hWeight).resolve_left hα.2.ne'
  apply eq_zero_of_involutionTraceForm_self R
  have hproj := P.involutionTraceForm_sub_splitProj Y (P.splitProj_mem Y)
  rw [map_sub, LinearMap.sub_apply, he _ (P.splitProj_mem Y), zero_sub, neg_eq_zero] at hproj
  exact hproj

private theorem rootSpace_le_zeroLeviRefinement {α : Module.Dual ℝ S.splitPart}
    (hα : α ∈ S.positiveRoots) (hz : α.comp (Submodule.inclusion h.2.1) = 0) :
    S.rootSpace α ≤ (T).nilradical := by
  intro Y hY
  have hlevi : Y ∈ P.leviLie := by
    rw [← P.rootSpace_zero_eq_leviLie, ← hz]
    exact rootSpace_le_restriction h α hY
  have hY₀ : Y ∈ P.zeroLevi.lieAlgebra := P.mem_zeroLevi_lieAlgebra.mpr (by
    simpa only [splitProj_eq_zero_of_refinement_root h hα hY, sub_zero] using
      P.sub_splitProj_mem_zeroLeviLieAlgebra hlevi)
  have hcomm := (P.mem_leviLie.mp hlevi).2 (P.splitProj S.regular) (P.splitProj_mem S.regular)
  have hEig := (S.mem_rootSpace.mp hY).2 S.regularElement
  refine (T).mem_nilradical_of_mem_eigenspace hα.2 (Y := ⟨Y, hY₀⟩) ?_
  rw [Module.End.mem_eigenspace_iff]
  apply Subtype.ext
  change (S.regular - P.splitProj S.regular) * Y - Y * (S.regular - P.splitProj S.regular) =
    α S.regularElement • Y
  rw [sub_mul, mul_sub, ← hcomm.eq, ← hEig]
  abel

private theorem nilradical_eq_sup_of_refinement : S.nilradical = P.nilradical ⊔ (T).nilradical := by
  refine le_antisymm (iSup₂_le fun α hα => ?_) (sup_le h.2.2 (nilradical_zeroLeviRefinement_le h))
  rcases restrict_positiveRoot_refinement h hα with hz | hp
  · exact (rootSpace_le_zeroLeviRefinement h hα hz).trans le_sup_right
  · exact (rootSpace_le_restriction h α).trans ((P.rootSpace_le_nilradical hp).trans le_sup_left)

private theorem disjoint_nilradical_zeroLeviRefinement : Disjoint P.nilradical (T).nilradical := by
  let A := adOp P.regular
  have hp : P.nilradical ≤ ⨆ μ ∈ {μ : ℝ | 0 < μ}, A.eigenspace μ := by
    refine iSup₂_le fun α hα Y hY => ?_
    have hy : Y ∈ A.eigenspace (α P.regularElement) :=
      Module.End.mem_eigenspace_iff.mpr ((P.mem_rootSpace.mp hY).2 P.regularElement)
    exact (le_iSup₂ (f := fun μ (_ : μ ∈ {μ : ℝ | 0 < μ}) => A.eigenspace μ) (α P.regularElement)
      (show α P.regularElement ∈ {μ : ℝ | 0 < μ} from hα.2)) hy
  have ht : (T).nilradical ≤ A.eigenspace 0 := by
    intro Y hY
    have hm := (P.mem_zeroLevi_lieAlgebra.mp (nilradical_le_lieAlgebra (T) hY)).2
    have he := ((P.mem_zeroLeviLieAlgebra _).mp hm P.regular P.regular_mem).1
    exact Module.End.mem_eigenspace_iff.mpr (by change P.regular * Y - Y * P.regular = _; simp [he])
  exact ((Module.End.eigenspaces_iSupIndep A).disjoint_biSup
    (show (0 : ℝ) ∉ {μ : ℝ | 0 < μ} from show ¬ 0 < (0 : ℝ) from lt_irrefl 0)).symm.mono hp ht

private def nilradicalRefinementEquiv : (P.nilradical × (T).nilradical) ≃ₗ[ℝ] S.nilradical := by
  let f : P.nilradical × (T).nilradical →ₗ[ℝ] S.nilradical :=
    (Submodule.inclusion h.2.2).coprod (Submodule.inclusion (nilradical_zeroLeviRefinement_le h))
  apply LinearEquiv.ofBijective f
  refine ⟨(injective_iff_map_eq_zero f).mpr ?_, ?_⟩
  · rintro ⟨X, Y⟩ hXY
    have he : (X : 𝔸) + (Y : 𝔸) = 0 := congrArg Subtype.val hXY
    have hx : (X : 𝔸) = -(Y : 𝔸) := eq_neg_of_add_eq_zero_left he
    have hx₀ := Submodule.disjoint_def.mp (disjoint_nilradical_zeroLeviRefinement h) (X : 𝔸)
      X.property (hx ▸ (T).nilradical.neg_mem Y.property)
    exact Prod.ext (Subtype.ext hx₀) (Subtype.ext (by simpa [hx₀] using he))
  · intro X
    have hx : (X : 𝔸) ∈ P.nilradical ⊔ (T).nilradical :=
      nilradical_eq_sup_of_refinement h ▸ X.property
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), Subtype.ext hab⟩

/-- The trace defining the refined half sum is the sum of the traces on the
 original nilradical and on the nilradical of the refined zero Levi. -/
theorem rho_eq_refinementSplit_add_refinementLevi (H : S.splitPart) : S.rho H =
    P.rho (refinementSplitProjection P S H) + (T).rho (refinementLeviProjection h H) := by
  let X : P.leviLieSubalgebra := ⟨H, P.mem_leviLie.mpr ⟨S.splitPart_le H.property,
    fun A hA => S.commute _ H.property _ (h.2.1 hA)⟩⟩
  let J := refinementLeviProjection h H
  let f := (adOp (X : 𝔸)).restrict (adOp_mapsTo_nilradical P X)
  let b := (T).nilradicalSplitAd J
  let F := S.nilradicalSplitAd H
  let e := nilradicalRefinementEquiv h
  have he : e.conj (f.prodMap b) = F := by
    apply LinearMap.ext
    intro Z
    obtain ⟨⟨Y, W⟩, rfl⟩ := e.surjective Z
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change e ((f.prodMap b) (e.symm (e (Y, W)))) = F (e (Y, W))
    rw [e.symm_apply_apply]
    apply Subtype.ext
    change adOp (H : 𝔸) (Y : 𝔸) + ((J : 𝔸) * W - W * J) =
      (H : 𝔸) * ((Y : 𝔸) + W) - ((Y : 𝔸) + W) * H
    have hm := (P.mem_zeroLevi_lieAlgebra.mp (nilradical_le_lieAlgebra (T) W.property)).2
    have hw := ((P.mem_zeroLeviLieAlgebra _).mp hm (P.splitProj H) (P.splitProj_mem H)).1
    change adOp (H : 𝔸) (Y : 𝔸) + (((H : 𝔸) - P.splitProj H) * W - W * ((H : 𝔸) - P.splitProj H)) = _
    rw [adOp_apply, sub_mul, mul_sub, hw, mul_add, add_mul]
    abel
  have htrace : LinearMap.trace ℝ S.nilradical F =
      LinearMap.trace ℝ P.nilradical f + LinearMap.trace ℝ (T).nilradical b := by
    rw [← he, LinearMap.trace_conj', LinearMap.trace_prodMap']
  change S.leviNilradicalTrace (S.splitLeviInclusion H) = P.leviNilradicalTrace X +
    (T).leviNilradicalTrace ((T).splitLeviInclusion J) at htrace
  rw [leviNilradicalTrace_split, P.leviNilradicalTrace_eq, leviNilradicalTrace_split] at htrace
  change 2 * S.rho H = 2 * P.rho (refinementSplitProjection P S H) + 2 * (T).rho J at htrace
  linarith

end Langlands.RealReductive.ParabolicPair
