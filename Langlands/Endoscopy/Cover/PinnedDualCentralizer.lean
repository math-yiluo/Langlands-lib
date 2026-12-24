import Langlands.Endoscopy.Cover.PinnedDualGroup
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Rational.NormalizerPointsInfiniteFieldProof
import Langlands.GroupScheme.Rational.RelativeRoots

/-! # The centralizer of the pinned matrix torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover.PinnedDualGroup

open LocalDuality TransferFactor Parameter Generic

universe u v w

/-- Every complex point comes from a character of the transported lattice. -/
theorem torusPoint_surjective
    {F K : Type u} [Field F] [Field K] [Algebra F K]
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
    {P : SplitPairing F K T I} {b : P.Base} {W : Type w} [Group W] {L : MatrixLGroup W}
    (D : PinnedDualGroup P b L) :
    Function.Surjective D.torusPoint := by
  intro s
  let e := (rationalCharacters.equivCharacterLattice D.pinning.torus).symm
  let t : SplitDual F K T := MonoidHom.mk'
    (fun y => rationalCharacterEval (e (D.datum.weightEquiv.symm y.toAdd)) s)
    (fun _ _ => by simp only [toAdd_mul, map_add, rationalCharacterEval_add])
  refine ⟨t, D.pinning.isSplitTorus.eq_of_characterValues_eq fun χ => ?_⟩
  rw [D.characterValues_torusPoint, characterValues_apply]
  change (rationalCharacterEval (e (D.datum.weightEquiv.symm (D.datum.weightMap χ))) s : ℂ) =
    (rationalCharacterEval (e χ) s : ℂ)
  rw [RootPairing.Equiv.weightEquiv_symm_weightMap]

/-- The torus centralizer in the matrix dual fibre equals the embedded torus. -/
theorem centralizer : CentralizerStatement.{u, v, w} := by
  intro F K _ _ _ T I P b W _ L D g hg hc
  change g ∈ L.dual at hg
  rw [D.dual_eq] at hg
  obtain ⟨x, rfl⟩ := hg
  have hx : x ∈ (torusCentralizer D.pinning.inclusion).carrier (Over.mk (𝟙 _)) := by
    rw [torusCentralizer_carrier_base, (normalizerPointsInfiniteField ℂ D.group
      D.pinning.isConnectedReductive D.pinning.torus D.pinning.inclusion
      ⟨D.pinning.isSplitTorus, D.pinning.isMaximalTorus.2.1⟩).2]
    apply Subgroup.mem_centralizer_iff.mpr
    intro y hy
    obtain ⟨s, rfl⟩ := SubgroupFunctor.mem_range.mp hy
    obtain ⟨t, rfl⟩ := D.torusPoint_surjective s
    apply D.matrix_injective
    rw [map_mul, map_mul]
    exact (hc t).symm
  rw [maximalTorusCentralizer ℂ D.group D.pinning.isConnectedReductive D.pinning.torus
    D.pinning.inclusion D.pinning.isMaximalTorus, SubgroupFunctor.mem_range] at hx
  obtain ⟨s, rfl⟩ := hx
  obtain ⟨t, rfl⟩ := D.torusPoint_surjective s
  exact ⟨t, rfl⟩

end Langlands.Endoscopy.Cover.PinnedDualGroup
