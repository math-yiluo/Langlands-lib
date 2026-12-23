import Langlands.Representation.RealReductive.CayleyReducingFamily
import Mathlib.GroupTheory.CosetCover

/-! # Parabolic coarsening along a family of restricted roots -/

noncomputable section
set_option autoImplicit false
open Langlands.LinearLieGroup
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v t
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} (S : ParabolicPair R) {ι : Type t}

/-- A generic point of a split subspace has no extra vanishing weights. -/
private theorem exists_separating_point (K : Submodule ℝ S.splitPart) :
    ∃ H : K, ∀ β : Module.Dual ℝ S.splitPart, S.rootSpace β ≠ ⊥ → β H = 0 →
      ∀ X ∈ K, β X = 0 := by
  classical
  let bad := {β : Module.Dual ℝ S.splitPart | S.rootSpace β ≠ ⊥ ∧ β.comp K.subtype ≠ 0}
  have : Finite bad := (S.finite_rootSpace_ne_bot.subset fun _ h => h.1).to_subtype
  have hsep : ∃ H : K, ∀ β : bad, (β.val.comp K.subtype) H ≠ 0 := by
    by_contra! hfail
    have hcover : ⋃ β : bad, (LinearMap.ker (β.val.comp K.subtype) : Set K) = Set.univ :=
      Set.eq_univ_of_forall fun X => by
        obtain ⟨β, hb⟩ := hfail X
        exact Set.mem_iUnion.mpr ⟨β, LinearMap.mem_ker.mpr hb⟩
    obtain ⟨β, hb⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ hcover
    exact β.property.2 (LinearMap.ker_eq_top.mp hb)
  obtain ⟨H, hH⟩ := hsep
  refine ⟨H, fun β hb he X hx => ?_⟩
  have hz : β.comp K.subtype = 0 := by_contra fun hn => hH ⟨β, hb, hn⟩ he
  exact DFunLike.congr_fun hz (⟨X, hx⟩ : K)

/-- The intersection of split root hyperplanes, inside the original split component. -/
def rootHyperplaneIntersection (α : ι → Module.Dual ℝ S.splitPart) : Submodule ℝ S.splitPart :=
  ⨅ i, LinearMap.ker (α i)

theorem mem_rootHyperplaneIntersection (α : ι → Module.Dual ℝ S.splitPart) (X : S.splitPart) :
    X ∈ S.rootHyperplaneIntersection α ↔ ∀ i, α i X = 0 :=
  Submodule.mem_iInf _

/-- Intersecting restricted root hyperplanes produces the split component
of a coarsening, without a sign condition on the initial chamber. -/
theorem exists_coarseningAt_of_roots (α : ι → Module.Dual ℝ S.splitPart)
    (ha : ∀ i, S.IsRoot (α i)) :
    ∃ H : S.splitPart, ∀ X : S.splitPart,
      (X : A) ∈ (S.coarseningAt H).splitPart ↔ ∀ i, α i X = 0 := by
  let K := S.rootHyperplaneIntersection α
  obtain ⟨H, hH⟩ := S.exists_separating_point K
  refine ⟨H, fun X => ⟨fun hx i => ?_, fun hx => ⟨X.prop, ?_⟩⟩⟩
  · obtain ⟨Y, hy, hn⟩ := (S.rootSpace (α i)).ne_bot_iff.mp (ha i).2
    obtain ⟨hl, he⟩ := S.mem_rootSpace.mp hy
    have hz : α i H.val = 0 := (S.mem_rootHyperplaneIntersection α _).mp H.prop i
    have hc : Commute (H.val : A) Y := sub_eq_zero.mp ((he H.val).trans (by rw [hz, zero_smul]))
    exact (smul_eq_zero.mp ((he X).symm.trans (sub_eq_zero.mpr (hx.2 Y hl hc)))).resolve_right hn
  · intro Y hy hc
    have hm : Y ∈ ⨆ (β : Module.Dual ℝ S.splitPart) (_ : β H.val = 0), S.rootSpace β := by
      rw [← S.lieAdEigenspace_eq_iSup_rootSpace]
      refine ⟨hy, Module.End.mem_eigenspace_iff.mpr ?_⟩
      rw [adOp_apply, hc.eq, sub_self, zero_smul]
    have hle : (⨆ (β : Module.Dual ℝ S.splitPart) (_ : β H.val = 0), S.rootSpace β) ≤
        (adOp (X : A)).eigenspace 0 := by
      refine iSup₂_le fun β hb => ?_
      by_cases hz : S.rootSpace β = ⊥
      · rw [hz]; exact bot_le
      have he := hH β hz hb X ((S.mem_rootHyperplaneIntersection α X).mpr hx)
      intro Z hZ
      exact Module.End.mem_eigenspace_iff.mpr (by rw [← he]; exact (S.mem_rootSpace.mp hZ).2 X)
    have he := Module.End.mem_eigenspace_iff.mp (hle hm)
    rw [adOp_apply, zero_smul] at he
    exact sub_eq_zero.mp he

/-- Equality of ambient subspaces for the common-kernel coarsening. -/
theorem exists_coarseningAt_splitPart_eq_map (α : ι → Module.Dual ℝ S.splitPart)
    (ha : ∀ i, S.IsRoot (α i)) :
    ∃ H : S.splitPart, (S.coarseningAt H).splitPart =
      (S.rootHyperplaneIntersection α).map S.splitPart.subtype := by
  obtain ⟨H, hH⟩ := S.exists_coarseningAt_of_roots α ha
  refine ⟨H, le_antisymm ?_ ?_⟩
  · intro X hx
    let Y : S.splitPart := ⟨X, S.coarseningAt_splitPart_le H hx⟩
    exact ⟨Y, (S.mem_rootHyperplaneIntersection α Y).mpr ((hH Y).mp hx), rfl⟩
  · rintro _ ⟨Y, hy, rfl⟩
    exact (hH Y).mpr ((S.mem_rootHyperplaneIntersection α Y).mp hy)

/-- The relative split component is spanned by normals to the hyperplanes
whose intersection is the outer split component. -/
theorem zeroLeviParabolic_splitPart_eq_span_normals (P : ParabolicPair R)
    (hle : P.splitPart ≤ S.splitPart) (C : ι → S.splitPart)
    (hp : ∀ X : S.splitPart, (X : A) ∈ P.splitPart ↔ ∀ i, traceForm (C i : A) X = 0) :
    (P.zeroLeviParabolic S hle).splitPart = Submodule.span ℝ (Set.range fun i => (C i : A)) := by
  let W := Submodule.span ℝ (Set.range fun i => (C i : A))
  have hw : W ≤ (P.zeroLeviParabolic S hle).splitPart := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    have hm := P.splitProj_mem (C i)
    have ht := (hp ⟨_, hle hm⟩).mp hm i
    have ho := P.involutionTraceForm_sub_splitProj (C i) hm
    change traceForm (C i : A) (P.splitProj (C i)) = 0 at ht
    rw [involutionTraceForm_comm, P.involutionTraceForm_of_split _ hm, traceForm_sub_left,
      ht, zero_sub, mul_neg, neg_eq_zero] at ho
    exact ⟨(C i).prop, LinearMap.mem_ker.mpr (eq_zero_of_involutionTraceForm_self R (by
      rw [P.involutionTraceForm_of_split _ hm, ho]))⟩
  refine le_antisymm ?_ hw
  intro X hx
  have hc := isCompl_orthogonal_involutionTraceForm R W
  have hX : X ∈ W ⊔ (involutionTraceForm R.dagger).orthogonal W := by
    rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨Y, hy, Z, hz, rfl⟩ := Submodule.mem_sup.mp hX
  have hZ : Z ∈ (P.zeroLeviParabolic S hle).splitPart := by
    simpa using (P.zeroLeviParabolic S hle).splitPart.sub_mem hx (hw hy)
  have hzp : Z ∈ P.splitPart := by
    refine (hp ⟨Z, hZ.1⟩).mpr fun i => ?_
    have he := LinearMap.BilinForm.mem_orthogonal_iff.mp hz (C i : A)
      (Submodule.subset_span (Set.mem_range_self i))
    rw [involutionTraceForm_comm, S.involutionTraceForm_of_split _ hZ.1] at he
    exact (mul_eq_zero.mp he).resolve_left two_ne_zero
  have he : Z = 0 := (P.splitProj_of_mem hzp).symm.trans hZ.2
  rwa [he, add_zero]

/-- An exponent annihilating generators of the inner split component
restricts to zero on the inner parabolic. -/
theorem zeroLeviParabolicInnerParameter_eq_zero_of_span (P : ParabolicPair R)
    (hle : P.splitPart ≤ S.splitPart) (C : ι → S.splitPart)
    (hs : (P.zeroLeviParabolic S hle).splitPart = Submodule.span ℝ (Set.range fun i => (C i : A)))
    (ν : S.ComplexDual) (hn : ∀ i, ν (C i) = 0) :
    P.zeroLeviParabolicInnerParameter S hle ν = 0 := by
  have hle' : (P.zeroLeviParabolic S hle).splitPart ≤ (LinearMap.ker ν).map S.splitPart.subtype := by
    rw [hs]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨C i, hn i, rfl⟩
  apply LinearMap.ext
  intro X
  obtain ⟨Y, hy, he⟩ := hle' X.prop
  have hY : (⟨X.1, X.2.1⟩ : S.splitPart) = Y := Subtype.ext he.symm
  change ν ⟨X.1, X.2.1⟩ = 0
  rw [hY]; exact hy

end Langlands.RealReductive.ParabolicPair
