import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCartanBases
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicRootSpaceSpan

/-! # Keeping the splitting coordinates on a smaller split part -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Module Set
attribute [local instance 100] LieRing.ofAssociativeRing

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootBases

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S T : ParabolicPair R} (B : RootBases T) (h : S.splitPart ≤ T.splitPart)
  (β : Dual ℝ S.splitPart)

private theorem restrict_le (α : Dual ℝ T.splitPart) :
    T.rootSpace α ≤ S.rootSpace (α.comp (Submodule.inclusion h)) := by
  intro X hX
  obtain ⟨hx, he⟩ := T.mem_rootSpace.mp hX
  exact S.mem_rootSpace.mpr ⟨hx, fun Y => he (Submodule.inclusion h Y)⟩

/-- All fine weights above a coarse weight, including the fibre at zero. -/
abbrev Fiber := {i : Index T // i.1.comp (Submodule.inclusion h) = β}

def fiberVector (i : Fiber h β) : S.rootSpace β :=
  ⟨B.vector i.val, by
    have hm : B.vector i.val ∈ S.rootSpace (i.val.1.comp (Submodule.inclusion h)) :=
      restrict_le h i.val.1 (B.basis _ i.val.2).property
    rwa [i.property] at hm⟩

private theorem independent_fiber : LinearIndependent ℝ (B.fiberVector h β) := by
  apply LinearIndependent.of_comp (S.rootSpace β).subtype
  exact B.independent.comp (fun i : Fiber h β => i.val) Subtype.val_injective

private theorem span_fiber : Submodule.span ℝ (range (B.fiberVector h β)) = ⊤ := by
  let f (i : Fiber h β) := B.vector i.val
  apply (Submodule.span_range_subtype_eq_top_iff (S.rootSpace β) (s := f)
    (fun i => (B.fiberVector h β i).property)).mpr
  let U := Submodule.span ℝ (range f)
  let V := ⨆ (γ) (_ : γ ≠ β), S.rootSpace γ
  have hu : U ≤ S.rootSpace β := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact (B.fiberVector h β i).property
  have hv : Disjoint (S.rootSpace β) V := S.iSupIndep_rootSpace β
  have hlie : R.lieAlgebra.toSubmodule ≤ U ⊔ V := by
    rw [← parabolicRootSpaceSpan T]
    refine iSup_le fun α => ?_
    by_cases ha : α.comp (Submodule.inclusion h) = β
    · apply le_sup_of_le_left
      intro X hX
      let Y : T.rootSpace α := ⟨_,hX⟩
      change (T.rootSpace α).subtype Y ∈ U
      rw [← (B.basis α).sum_repr Y, map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      exact U.smul_mem _ (Submodule.subset_span ⟨⟨⟨α,i⟩,ha⟩,rfl⟩)
    · exact le_sup_of_le_right ((restrict_le h α).trans
        (le_iSup₂ (f := fun γ (_ : γ ≠ β) => S.rootSpace γ) _ ha))
  refine le_antisymm hu fun X hX => ?_
  obtain ⟨Y,hy,Z,hz,rfl⟩ := Submodule.mem_sup.mp (hlie (S.mem_rootSpace.mp hX).1)
  have hz' : Z ∈ S.rootSpace β := by
    simpa using (S.rootSpace β).sub_mem hX (hu hy)
  rw [Submodule.disjoint_def.mp hv Z hz' hz, add_zero]
  exact hy

/-- Group the vectors by restriction of their weights. No volume rescaling occurs. -/
def coarsen : RootBases S where
  basis β :=
    let A := Basis.mk (B.independent_fiber h β) (B.span_fiber h β).ge
    A.reindex (A.indexEquiv (Module.finBasis ℝ _))

theorem range_coarsen_basis :
    range ((B.coarsen h).basis β) = range (B.fiberVector h β) := by
  simp only [coarsen, Basis.range_reindex, Basis.coe_mk]

theorem vector_coarsen (i : Index S) :
    ∃ j : Index T, j.1.comp (Submodule.inclusion h) = i.1 ∧
      B.vector j = (B.coarsen h).vector i := by
  have hx : (B.coarsen h).basis i.1 i.2 ∈ range ((B.coarsen h).basis i.1) := mem_range_self _
  rw [B.range_coarsen_basis] at hx
  obtain ⟨j,hj⟩ := hx
  exact ⟨j.val, j.property, congrArg Subtype.val hj⟩

theorem range_vector_coarsen : range (B.coarsen h).vector = range B.vector := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨i,rfl⟩
    obtain ⟨j,_,hj⟩ := B.vector_coarsen h i
    exact ⟨j,hj⟩
  · rintro _ ⟨j,rfl⟩
    let α := j.1.comp (Submodule.inclusion h)
    have hx : B.fiberVector h α ⟨j,rfl⟩ ∈ range (B.fiberVector h α) := mem_range_self _
    rw [← B.range_coarsen_basis] at hx
    obtain ⟨k,hk⟩ := hx
    exact ⟨⟨α,k⟩,congrArg Subtype.val hk⟩

theorem cartanPaired_coarsen (hc : B.CartanPaired) : (B.coarsen h).CartanPaired := by
  intro i hi
  obtain ⟨j,hj,he⟩ := B.vector_coarsen h i
  rw [B.range_vector_coarsen, ← he]
  apply hc j
  intro hz
  apply hi
  rw [← hj, hz]
  rfl

/-- Membership in the inversion basis can be checked in the original fine coordinates. -/
theorem mem_coarsen_inversionBasis (b : WeylLift S Q) (w : WeylLift P Q) (X : w.reverseSpace) :
    X ∈ range ((B.coarsen h).inversionBasis b w) ↔ ∃ i, R.ad b.rep (B.vector i) = (X : 𝔸) := by
  rw [mem_inversionBasis]
  change (X : 𝔸) ∈ range (R.ad b.rep ∘ (B.coarsen h).vector) ↔
    (X : 𝔸) ∈ range (R.ad b.rep ∘ B.vector)
  rw [range_comp, range_comp, B.range_vector_coarsen]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.RootBases
