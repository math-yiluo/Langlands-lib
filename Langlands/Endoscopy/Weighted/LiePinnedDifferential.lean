import Langlands.Endoscopy.Weighted.LiePinnedCover
import Langlands.Endoscopy.Weighted.LiePinnedCentralizer
import Langlands.Endoscopy.Weighted.DiagramLeviCoverProof
import Langlands.Endoscopy.Weighted.DiagramLieCoverLie
import Langlands.GroupScheme.Rational.RankOneGaloisParabolicDescent

/-! # Faithful Lie coordinates for the full preimage of an adjoint Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LiePinnedCoverLevi

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard ConnectedCentreDatum
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {M N : DiagramPinned F K} (V : LiePinnedCoverLevi M N)

/-- A dominant cocharacter cutting out the selected simple roots. -/
def IsFace (ν : N.datum.Y) : Prop :=
  ∀ j : N.datum.base.support, 0 ≤ N.datum.datum.root' j ν ∧
    (N.datum.datum.root' j ν = 0 ↔ j ∈ Set.range V.simple)

/-- A group map into the ambient group, inducing the given torus map and
    landing in the centralizer cut out by a cocharacter on the selected face. -/
structure Realization where
  f : M.group ⟶ N.group
  ν : N.datum.Y
  face : V.IsFace ν
  restrict : M.pin.toSplitPinning.inclusion ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map f =
    CommGroupScheme.groupHom ((CommGroupScheme.baseChange (algebraBaseMap F K)).map V.torus) ≫
      N.pin.toSplitPinning.inclusion
  image : SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map f) ≤
    Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ N.pin.toSplitPinning.inclusion)

end Langlands.Endoscopy.Weighted.LiePinnedCoverLevi

namespace Langlands.Endoscopy.Weighted.LiePinnedCover

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

variable {F K : Type} [Field F] [Field K] [Algebra F K]
    {M N : DiagramPinned F K} (P : LiePinnedCover M N)

/-- The subgroup in the semisimple cover is the full preimage of the
    cocharacter centralizer in the adjoint group, over the geometric field. -/
structure Face where
  ν : N.datum.Y
  face : P.levi.IsFace ν
  preimage : SubgroupFunctor.range ((GroupScheme.baseChange (algebraBaseMap F K)).map P.i) =
    (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ N.pin.toSplitPinning.inclusion)).comap
      ((GroupScheme.baseChange (algebraBaseMap F K)).map P.π)

variable {P}

/-- Realize the torus map by the composite from the covering Levi. -/
def Face.realization (D : P.Face) : P.levi.Realization where
  f := P.i ≫ P.π
  ν := D.ν
  face := D.face
  restrict := P.square
  image := by
    rw [Functor.map_comp]
    exact (SubgroupFunctor.range_comp_le_iff _ _ _).mpr D.preimage.le

variable [CharZero F]

/-- Central isogenies with semisimple source are injective on Lie algebras
    in characteristic zero. -/
theorem injective_of_semisimple {C G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom C.X.hom] [IsAffineHom G.X.hom] (hC : IsSemisimple C)
    {π : C ⟶ G} (hπ : IsCentralIsogeny π) : Function.Injective (Lie.targetMapLinear π F) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro Z hZ
  have := hC.isConnectedReductive.smooth
  have := hC.isConnectedReductive.connectedSpace
  have hz : Z.toMul.val ≫ π.hom.hom = 1 :=
    congrArg (fun W : Additive (lieKernel G F) => W.toMul.val) hZ
  have hc : Z.toMul.val ∈ (center C).carrier _ :=
    (isCentral_kernelι_iff _).mp hπ.isCentral_kernelι _ _ hz
  have htop := Lie.elementCentralizerLie_eq_top_of_elementCentralizer_eq_top C Z.toMul
    (Lie.elementCentralizer_eq_top_of_mem_center_lie Z.toMul hc)
  let c := Lie.finiteCoordinates C
  let _ : LieRing (Additive (lieKernel C (CommRingCat.of F))) :=
    Lie.instAffineKernelLieRing (R := CommRingCat.of F) (A := CommRingCat.of F) C
  let _ : LieAlgebra (CommRingCat.of F) (Additive (lieKernel C (CommRingCat.of F))) :=
    Lie.instAffineKernelLieAlgebra (R := CommRingCat.of F) (A := CommRingCat.of F) C
  have hrad := Lie.semisimpleLieAlgebraCharZero F C hC
  let Z' : Additive (lieKernel C (CommRingCat.of F)) := Z
  have hcen : Z' ∈ LieAlgebra.center (CommRingCat.of F)
      (Additive (lieKernel C (CommRingCat.of F))) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro Y
    have hY := (Lie.mem_elementCentralizerLie_iff_adjointDifferential c Z.toMul Y.toMul).mp
      (htop ▸ Submodule.mem_top)
    apply (c.equiv (CommAlgCat.of (CommRingCat.of F) (CommRingCat.of F))).injective
    rw [← Lie.adjointDifferentialLieHom_apply_bracket, map_zero]
    exact hY
  have hmem := LieAlgebra.center_le_radical _ _ hcen
  rw [LieAlgebra.HasTrivialRadical.radical_eq_bot] at hmem
  exact (LieSubmodule.mem_bot _).mp hmem

/-- Differential into the ambient adjoint Lie algebra. -/
def differential (P : LiePinnedCover M N) : M.lie →ₗ[F] N.lie :=
  Lie.targetMapLinear (P.i ≫ P.π) F

theorem differential_injective (P : LiePinnedCover M N) : Function.Injective P.differential := by
  have : IsAffineHom P.ambient.X.hom := P.semisimple.isConnectedReductive.isAffineHom
  have : Mono P.i.hom.hom := P.closed.mono_overHom
  intro X Y h
  apply Lie.targetMapLinear_injective P.i F
  apply injective_of_semisimple P.semisimple P.isogeny
  rw [← DiagramLeviCoverProof.targetMapLinear_comp, ← DiagramLeviCoverProof.targetMapLinear_comp]
  exact h

end Langlands.Endoscopy.Weighted.LiePinnedCover
