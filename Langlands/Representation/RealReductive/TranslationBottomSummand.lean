import Langlands.Representation.RealReductive.CompactCartanBottomFactor
import Langlands.Representation.RealReductive.JacquetTranslationCompact
import Langlands.Representation.RealReductive.HarishChandraTranslationExactness
import Langlands.Representation.RealReductive.GKCompositionFactorSum
import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthReductionProof

/-! # Translation by the irreducible bottom summand -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
open Langlands.Archimedean
open Langlands.LinearAlgebra (projection_commute_of_invariant)
namespace Langlands.RealReductive.GKModule
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w s i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (X : GKModule.{u,v,w} R) {F : GKModule.{u,v,s} R} {E : GKModule.{u,v,i} R}
  {f : F.Space →ₗ[ℂ] E.Space}

/-- Equivariance of tensoring on the left by the identity. -/
theorem IsIntertwiner.lTensor (hf : F.IsIntertwiner E f) :
    (X.tensor F).IsIntertwiner (X.tensor E) (f.lTensor X.Space) := by
  constructor
  · intro k z
    change (f.lTensor X.Space) (tensorKRepresentation X.compactAction F.compactAction k z) =
      tensorKRepresentation X.compactAction E.compactAction k (f.lTensor X.Space z)
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp only [tensorKRepresentation_tmul, LinearMap.lTensor_tmul, hf.1]
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  · intro Z z
    change (f.lTensor X.Space) (tensorLieAction X.lieAction F.lieAction Z z) =
      tensorLieAction X.lieAction E.lieAction Z (f.lTensor X.Space z)
    induction z using TensorProduct.inductionOn with
    | tmul x y => simp only [tensorLieAction_tmul, LinearMap.lTensor_tmul, map_add, hf.2]
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]

variable (χ : R.envelopingCenter → ℂ) (hI : R.IsInnerType)

/-- The induced map of generalized central blocks for a morphism of tensor factors. -/
def translationFactorMap (hf : F.IsIntertwiner E f) :
    (X.translation F χ hI).Space →ₗ[ℂ] (X.translation E χ hI).Space :=
  generalizedEigenspaceMap χ (f.lTensor X.Space)
    (fun z => lift_apply_map_of_intertwines _ _ _ (hf.lTensor X).2 z.val)

theorem isIntertwiner_translationFactorMap (hf : F.IsIntertwiner E f) :
    (X.translation F χ hI).IsIntertwiner (X.translation E χ hI) (X.translationFactorMap χ hI hf) :=
  ⟨fun k x => Subtype.ext ((hf.lTensor X).1 k (x : (X.tensor F).Space)),
   fun Z x => Subtype.ext ((hf.lTensor X).2 Z (x : (X.tensor F).Space))⟩

private theorem intertwiner_projection (S T : GKStableSubspaces F.compactAction F.lieAction)
    (hst : IsCompl S.val T.val) :
    F.IsIntertwiner (F.ofStable S) (S.val.projectionOnto T.val hst) :=
  ⟨fun k x => Subtype.ext (projection_commute_of_invariant hst (F.compactAction k)
    (S.property.1 k) (T.property.1 k) x),
   fun Z x => Subtype.ext (projection_commute_of_invariant hst (F.lieAction Z)
    (S.property.2 Z) (T.property.2 Z) x)⟩

/-- Discard an invariant summand whose tensor with `X` has no block at `χ`. -/
theorem translation_equivalent_of_compl_eq_bot (F : GKModule.{u,v,s} R)
    (S T : GKStableSubspaces F.compactAction F.lieAction) (hst : IsCompl S.val T.val)
    (hz : generalizedEigenspace (X.tensor (F.ofStable T)).lieAction χ = ⊥) :
    (X.translation (F.ofStable S) χ hI).IsEquivalent (X.translation F χ hI) := by
  have hj : (F.ofStable S).IsIntertwiner F S.val.subtype := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hp := intertwiner_projection (F := F) S T hst
  have hq := intertwiner_projection (F := F) T S hst.symm
  let J := X.translationFactorMap χ hI hj
  let P := X.translationFactorMap χ hI hp
  let Q := X.translationFactorMap χ hI hq
  have hinj : Function.Injective J := by
    intro x y h
    exact Subtype.ext (Module.Flat.lTensor_preserves_injective_linearMap S.val.subtype
      Subtype.val_injective (congrArg Subtype.val h))
  have hsurj : Function.Surjective J := by
    intro x
    have hzero : (Q x).val = 0 := (Submodule.mem_bot ℂ).mp (hz ▸ (Q x).property)
    have hsplit (z : X.Space ⊗[ℂ] F.Space) :
        S.val.subtype.lTensor X.Space ((S.val.projectionOnto T.val hst).lTensor X.Space z) +
        T.val.subtype.lTensor X.Space ((T.val.projectionOnto S.val hst.symm).lTensor X.Space z) = z := by
      induction z using TensorProduct.inductionOn with
      | tmul a b =>
        simp only [LinearMap.lTensor_tmul, ← TensorProduct.tmul_add]
        exact congrArg (fun y => a ⊗ₜ[ℂ] y) (S.val.projection_add_projection_eq_self hst b)
      | add a b ha hb => simp only [map_add]; rw [add_add_add_comm, ha, hb]
    refine ⟨P x, Subtype.ext ?_⟩
    have hh : (J (P x)).val + T.val.subtype.lTensor X.Space (Q x).val = x.val := hsplit x.val
    have hq0 : T.val.subtype.lTensor X.Space (Q x).val = 0 :=
      (congrArg (T.val.subtype.lTensor X.Space) hzero).trans (map_zero _)
    rwa [hq0, add_zero] at hh
  exact ⟨LinearEquiv.ofBijective J ⟨hinj, hsurj⟩, X.isIntertwiner_translationFactorMap χ hI hj⟩

open JacquetTranslation
open private compact_stable from Langlands.Representation.RealReductive.JacquetTranslationCompact

variable [ConnectedSpace G] [FiniteDimensional ℂ F.Space]
  {t : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (t →ₗ[ℝ] ℂ)}
  {lam μ η : t →ₗ[ℝ] ℂ}

/-- In a finite-dimensional module of a connected group the cyclic span is
stable under the maximal compact subgroup as well as the Lie algebra. -/
def cyclicStable (F : GKModule.{u,v,s} R) [FiniteDimensional ℂ F.Space] (u : F.Space) :
    GKStableSubspaces F.compactAction F.lieAction := by
  let S := cyclicLieSubmodule F.lieAction u
  have hS : ∀ Y, ∀ x ∈ S, F.lieAction Y x ∈ S := fun Y _ => cyclicLieSubmodule_stable _ _ Y
  exact ⟨S, compact_stable R F S hS, hS⟩

/-- A bottom vector of multiplicity one generates an irreducible joint module. -/
theorem isIrreducible_cyclicStable_of_bottom (ht : R.IsCompactCartan t)
    {u : F.Space} (hu : R.IsCompactCartanBottomVector Δ η F.lieAction u) :
    (F.ofStable (F.cyclicStable u)).IsIrreducible := by
  let S := cyclicLieSubmodule F.lieAction u
  let u₀ : S := ⟨u, mem_cyclicLieSubmodule _ _⟩
  have hne : u₀ ≠ 0 := fun e => hu.1 (congrArg Subtype.val e)
  refine ⟨nontrivial_of_ne u₀ 0 hne, fun W _ hW => ?_⟩
  have hW' (Y : R.complexLieAlgebra) (x : F.Space) (hx : x ∈ W.map S.subtype) :
      F.lieAction Y x ∈ W.map S.subtype := by
    obtain ⟨v, hv, rfl⟩ := hx
    exact ⟨_, hW Y _ hv, rfl⟩
  have hle : W.map S.subtype ≤ S := by
    rintro _ ⟨v, _, rfl⟩
    exact v.property
  rcases R.cyclicLieSubmodule_simple_of_weightLine ht F.lieAction hu.2.1.1 hu.2.2 _ hW' hle with h | h
  · left
    refine eq_bot_iff.mpr fun y hy => (Submodule.mem_bot ℂ).mpr (Subtype.ext ?_)
    have hy' : S.subtype y ∈ W.map S.subtype := Submodule.mem_map_of_mem hy
    exact (Submodule.mem_bot ℂ).mp (h ▸ hy')
  · right
    refine top_unique fun y _ => ?_
    have hy : S.subtype y ∈ W.map S.subtype := h.symm ▸ y.property
    obtain ⟨v, hv, hvy⟩ := hy
    exact (show v = y from Subtype.ext hvy) ▸ hv

/-- Downward translation with a finite-dimensional factor having a bottom line
agrees with translation by its irreducible cyclic bottom summand. -/
theorem translation_equivalent_cyclicStable_of_bottom (ht : R.IsCompactCartan t)
    (hΔ : R.IsPositiveSystem t Δ) (him : ∀ x, (lam x).re = 0) (hd : R.IsDominant t Δ lam)
    (hX : HasSpecifiedInfinitesimalCharacter R X.lieAction
      (R.compactCartanCentralCharacter ht hΔ (lam + μ)))
    {u : F.Space} (hu : R.IsCompactCartanBottomVector Δ (-μ) F.lieAction u) :
    (X.translation (F.ofStable (F.cyclicStable u)) (R.compactCartanCentralCharacter ht hΔ lam) hI).IsEquivalent
      (X.translation F (R.compactCartanCentralCharacter ht hΔ lam) hI) := by
  let S := F.cyclicStable u
  obtain ⟨C, hSC, hC⟩ := R.exists_complexLieAlgebra_invariant_complement ht F.lieAction
    hu.2.1.1 S.val S.property.2
  let T : GKStableSubspaces F.compactAction F.lieAction := ⟨C, compact_stable R F C hC, hC⟩
  apply X.translation_equivalent_of_compl_eq_bot _ hI F S T hSC
  exact R.generalizedEigenspace_eq_bot_of_disjoint_bottom ht hΔ him hd X.lieAction hX
    hu.2.1 hu.2.2 hSC.disjoint (F.ofStable T).lieAction (fun _ _ => rfl)

/-- The cyclic summand inherits the full bottom line with its specified weight. -/
theorem bottomVector_cyclicStable {u : F.Space}
    (hu : R.IsCompactCartanBottomVector Δ η F.lieAction u) :
    ∃ v, R.IsCompactCartanBottomVector Δ η (F.ofStable (F.cyclicStable u)).lieAction v := by
  let S := F.cyclicStable u
  let v : S.val := ⟨u, mem_cyclicLieSubmodule _ _⟩
  let d := (F.ofStable S).lieAction
  refine ⟨v, fun h => hu.1 (congrArg Subtype.val h),
    R.hasPositiveRootShiftWeights_of_submodule (S := S.val) hu.2.1 d (fun _ _ => rfl), ?_⟩
  apply le_antisymm
  · intro y hy
    have hw : S.val.subtype y ∈ R.compactCartanWeightSpace F.lieAction η := by
      apply R.mem_compactCartanWeightSpace.mpr
      intro Z
      exact congrArg S.val.subtype (R.mem_compactCartanWeightSpace.mp hy Z)
    rw [hu.2.2] at hw
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hw
    exact Submodule.mem_span_singleton.mpr ⟨a, Subtype.ext ha⟩
  · apply Submodule.span_le.mpr
    rintro _ (rfl : _ = v)
    have hw : u ∈ R.compactCartanWeightSpace F.lieAction η :=
      hu.2.2.symm ▸ Submodule.mem_span_singleton_self u
    exact R.mem_compactCartanWeightSpace.mpr fun Z =>
      Subtype.ext (R.mem_compactCartanWeightSpace.mp hw Z)

end Langlands.RealReductive.GKModule
