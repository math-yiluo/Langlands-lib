import Langlands.Geometry.Perverse.SupportDimension
import Langlands.Geometry.Perverse.GeometricDetectionProof
import WeilConjectures.Mathlib.Topology.LocallyClosed
import WeilConjectures.Topology.KrullDimension.Specialization
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.StalkZeroLocus

/-! # Dimension of the closure of the nonzero locus -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Topology
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

/-- A point of the closure of a constructible set in a noetherian quasi-sober
space is a specialization of a point of the set. -/
lemma closure_subset_specializations {T : Type*} [TopologicalSpace T]
    [TopologicalSpace.NoetherianSpace T] [QuasiSober T] {s : Set T} (hs : IsConstructible s) :
    closure s ⊆ ⋃ y ∈ s, closure {y} := by
  induction s, hs using BooleanSubalgebra.closure_sdiff_sup_induction with
  | isSublattice =>
    exact ⟨fun _ h _ k ↦ ⟨h.1.union k.1, h.2.union k.2⟩,
      fun _ h _ k ↦ ⟨h.1.inter k.1, h.2.inter_isOpen k.2 k.1⟩⟩
  | bot_mem => exact ⟨isOpen_empty, .empty⟩
  | top_mem => exact ⟨isOpen_univ, .univ⟩
  | sdiff U hU V hV =>
    have h : IsLocallyClosed (U \ V) := ⟨U, Vᶜ, hU.1, hV.1.isClosed_compl, rfl⟩
    exact h.closure_subset_iUnion_closure_singleton
  | sup U _ V _ hU hV =>
    change closure (U ∪ V) ⊆ _
    rw [closure_union]
    exact Set.union_subset (hU.trans (Set.biUnion_subset_biUnion_left Set.subset_union_left))
      (hV.trans (Set.biUnion_subset_biUnion_left Set.subset_union_right))

variable {k : Type u} [Field k] (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}

lemma isConstructible_nonzeroLocus (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a]
    [QuasiCompact a] (K : Db ℓ X) : IsConstructible (nonzeroLocus ℓ K) := by
  have he : nonzeroLocus ℓ K = (complexStalkZeroLocus ℓ K.obj)ᶜ := by
    ext x
    simp only [nonzeroLocus, Set.mem_ofPred_eq, Set.mem_compl_iff, complexStalkZeroLocus,
      Set.mem_iInter, not_forall]
    exact exists_congr fun i ↦ not_congr (isZero_fiber_iff ℓ X x _ (ordinary_constructible ℓ K i))
  rw [he]
  have : LocallyOfFiniteType (Over.mk a).hom := ‹LocallyOfFiniteType a›
  have : QuasiCompact (Over.mk a).hom := ‹QuasiCompact a›
  exact (isConstructible_complexStalkZeroLocus (Over.mk a) K.property).compl

lemma dim_closedSupport_le (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a]
    [QuasiCompact a] (K : Db ℓ X) (b n : ℤ) (hb : K.obj.IsGE b) (hn : le ℓ X n K) :
    topologicalKrullDim (closedSupport ℓ K) ≤ ((n - b).toNat : ℕ∞) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  refine topologicalKrullDim_le_of_subset_iUnion_closure_singleton isClosed_closure
    (closure_subset_specializations (isConstructible_nonzeroLocus ℓ a K)) ?_
  rintro x ⟨i, hi⟩
  have hbi : b ≤ i := by
    by_contra! h
    exact hi ((fiber ℓ X x).map_isZero ((DerivedCategory.isGE_iff K.obj _).mp hb i h))
  exact (hn x i hi).2.trans (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr (by omega)))

theorem supportDimension : SupportDimensionStatement.{u} := by
  intro k _ ℓ _ X a _ _ K
  exact ⟨isConstructible_nonzeroLocus ℓ a K, dim_closedSupport_le ℓ a K⟩

end Langlands.Geometry.Perverse
