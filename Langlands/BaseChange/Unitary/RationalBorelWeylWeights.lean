import Langlands.BaseChange.Unitary.RationalBorelRootCoordinates
import Langlands.GroupScheme.Rational.QuasiSplitMaximalTorusCentralizerProof

/-! # The Weyl group comparison for the Borel weights -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel

universe u

variable {k G : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  {M : RationalBorelModel k B} (D : RationalRootModel M R)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

private local instance : IsAffineHom M.group.X.hom := M.reductive.isAffineHom
private local instance : Smooth M.group.X.hom := M.reductive.smooth

/-- The Borel's maximal torus is the full centralizer of the split torus. -/
theorem torusCentralizer_splitInclusion :
    (torusCentralizer D.splitInclusion).IsRepresentedBy (M.torusToBorel ≫ M.borelMap) := by
  refine quasiSplitMaximalTorusCentralizer k M.group
    ⟨M.reductive, M.borel, M.borelMap, M.isBorelPair.1⟩ M.torus D.split
      (M.torusToBorel ≫ M.borelMap) D.splitInclusion D.splitToTorus
      M.isBorelPair.2 D.isMaximalSplitTorus_splitInclusion ?_
  exact (Category.assoc _ _ _).symm

theorem positiveRoots_mem (i : Fin R.count) :
    D.positiveRoots i ∈ relativeRoots D.borelSplitInclusion :=
  (D.positiveRoots_complete _).mpr (Or.inl ⟨i, rfl⟩)

theorem positiveRoots_injective : Function.Injective D.positiveRoots := by
  intro i j h
  apply R.root_injective
  simpa only [characterCoordinates_positiveRoots] using congrArg D.characterCoordinates h

/-- The Borel contains the full ambient Lie weight space for each of its nonzero weights. -/
theorem finrank_weightSpace_borel (ν : cocharacterLattice D.split)
    (hB : (Dynamic.parabolic (CommGroupScheme.groupHom ν ≫ D.splitInclusion)).IsRepresentedBy
      M.borelMap) (α : characterLattice D.split) (hα : 0 ≤ latticePairing D.split α ν) :
    Module.finrank k (weightSpace D.borelSplitInclusion α) =
      Module.finrank k (weightSpace D.splitInclusion α) := by
  let : Mono M.borelMap.hom.hom := hB.1
  let f := (Lie.targetMapLinear M.borelMap k).restrict
    (p := weightSpace D.borelSplitInclusion α) (q := weightSpace D.splitInclusion α)
      (fun x hx => targetMapLinear_mem_weightSpace D.borelSplitInclusion M.borelMap hx)
  apply LinearEquiv.finrank_eq
  apply LinearEquiv.ofBijective f
  constructor
  · intro x y he
    apply Subtype.ext
    exact Lie.targetMapLinear_injective M.borelMap k (congrArg Subtype.val he)
  · intro x
    have hx : x.val ∈ nonnegativeWeightSpan D.splitInclusion ν := by
      rw [nonnegativeWeightSpan_def]
      exact (le_iSup₂
        (f := fun χ (_ : 0 ≤ latticePairing D.split χ ν) => weightSpace D.splitInclusion χ)
          α hα) x.property
    obtain ⟨z, hz⟩ := exists_lieKernel_of_mem_nonnegativeWeightSpan dynamicLie
      D.isSplitTorus_split D.splitInclusion ν M.borelMap hB x.val hx
    have hzx : Lie.targetMapLinear M.borelMap k (Additive.ofMul z) = x.val :=
      Additive.toMul.injective (Subtype.ext hz)
    have hzw := StarActionQuasiSplit.mem_weightSpace_of_targetMapLinear M.borelMap
      D.borelSplitInclusion (χ := α) (by rw [hzx]; exact x.property)
    exact ⟨⟨Additive.ofMul z, hzw⟩, Subtype.ext hzx⟩

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalRootModel
