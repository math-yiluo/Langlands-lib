import Langlands.Endoscopy.Weighted.FrameCoverShift
import Langlands.Endoscopy.Weighted.AlignedLie
import Langlands.GroupScheme.Lie.KernelBaseChangeSpan

/-! # Common covering Levi and central shift under geometric alignment -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Weighted.FrameLeviCover.Shift
open GroupScheme RationalLie
open scoped GroupScheme.Lie.FieldLie RationalLie

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 230000

variable {F : Type} [Field F] [CharZero F]
  {G H G' : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom G'.X.hom]
  {i : H ⟶ G} {B : FrameLeviCover i} {x : Space H} (S : B.Shift x)

/-- Keep the covering Levi `B.P`, its map to `H`, and the original
central shift, even when the ambient connected centralizer changes. -/
structure Realization (i' : H ⟶ G') where
  ambient : FrameLeviCover i'
  j : B.P ⟶ ambient.C
  square : LeviPreimage (ambient.π ≫ ambient.d) i' j B.f
  central : Lie.elementCentralizer G' (Lie.targetMapLinear i' F S.z).toMul = ⊤

variable {i' : H ⟶ G'} {K : Type} [Field K] [Algebra F K]

omit [CharZero F] in
private theorem bracket [LocallyOfFiniteType G.X.hom] (y : Additive (lieKernel G K)) :
    ⁅lieKernelMapLinear G (Algebra.ofId F K) (Lie.targetMapLinear i F S.z), y⁆ = 0 := by
  have hy := Lie.mem_span_range_lieKernelMapLinear G K y
  induction hy using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨z, rfl⟩ := hv
    rw [← Lie.lieKernelMapLinear_lie]
    let c := Lie.finiteCoordinates G
    let w := Lie.targetMapLinear i F S.z
    have hm : z ∈ Lie.elementCentralizerLie G w.toMul := by
      rw [Lie.elementCentralizerLie_eq_top_of_elementCentralizer_eq_top G w.toMul S.central]
      exact Submodule.mem_top
    have ht := (Lie.mem_elementCentralizerLie_iff_adjointDifferential_self c w.toMul z.toMul).mp hm
    have he : ⁅w, z⁆ = 0 := by
      apply (c.equiv (.of (CommRingCat.of F) F)).injective
      rw [← Lie.adjointDifferentialLieHom_apply_bracket, map_zero]
      exact ht
    exact (congrArg (lieKernelMapLinear G (Algebra.ofId F K)) he).trans (map_zero _)
  | zero => rw [lie_zero]
  | add v w _ _ hv hw => rw [lie_add, hv, hw, add_zero]
  | smul a v _ hv => rw [lie_smul, hv, smul_zero]

/-- The common central summand is central in the second ambient group. -/
theorem central_of_aligned (a : LeviPreimage.Aligned K i i') (hG' : IsConnectedReductive G') :
    Lie.elementCentralizer G' (Lie.targetMapLinear i' F S.z).toMul = ⊤ := by
  have := B.cover.isConnectedReductive.smooth
  have := hG'.smooth
  apply FrameLeviCover.central hG'
  apply (LieModule.mem_maxTrivSubmodule F (Space G') (Space G') _).mpr
  intro y
  rw [← lie_skew, neg_eq_zero]
  exact a.central S.z S.bracket y

/-- Geometric alignment suffices because the comparison of the two
inverse images is unique over `H` and hence descends. -/
theorem exists_realization [IsGalois F K] (a : LeviPreimage.Aligned K i i')
    (B' : FrameLeviCover i') : Nonempty (S.Realization i') := by
  obtain ⟨e, he, _⟩ := B.square.compareGeometric B'.square B.cover B'.cover B.red a
  refine ⟨⟨B', e.hom ≫ B'.j, ⟨B'.square.mono, ⟨?_, ?_⟩, ?_⟩,
    S.central_of_aligned a B'.cover.isConnectedReductive⟩⟩
  · have := B'.square.represents.1
    rw [Grp.comp_hom_hom]
    infer_instance
  · exact (SubgroupFunctor.range_iso_comp e _).trans B'.square.represents.2
  · rw [Category.assoc, B'.square.commutes, ← Category.assoc, he]

namespace Realization
variable {S} (A : S.Realization i')

/-- Use the original preimage group itself in the new ambient cover. -/
def cover : FrameLeviCover i' where
  A := A.ambient.A
  a := A.ambient.a
  split := A.ambient.split
  levi := A.ambient.levi
  D := A.ambient.D
  C := A.ambient.C
  d := A.ambient.d
  π := A.ambient.π
  cover := A.ambient.cover
  P := B.P
  red := B.red
  j := A.j
  f := B.f
  square := A.square

def lift : A.cover.Shift x := ⟨S.z, S.w, A.central, S.image⟩

omit [CharZero F] in
theorem shift_eq (u : Space B.P) : A.lift.shift u = S.shift u := rfl

end Realization
end Langlands.Endoscopy.Weighted.FrameLeviCover.Shift
