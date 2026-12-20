import Langlands.Endoscopy.Weighted.DiagramLieCover
import Langlands.GroupScheme.Lie.SemisimpleLieAlgebraCharZeroProof
import Langlands.GroupScheme.Lie.AdjointDifferentialCentralizer
import Langlands.GroupScheme.Lie.SemisimpleCentrality

/-! # The Lie algebra of a simply connected derived cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

namespace DiagramLieCoverLie

variable {k : Type} [Field k] [CharZero k]
  {G D A : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom A.X.hom]

/-- In characteristic zero the simply connected derived cover is injective on Lie algebras:
a tangent vector in its kernel is central, and the Lie algebra of a semisimple group has
trivial centre. -/
theorem targetMapLinear_injective {i : D ⟶ G} {p : A ⟶ D}
    (h : IsSimplyConnectedDerivedCover i p) :
    Function.Injective (Lie.targetMapLinear (p ≫ i) k) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro Z hZ
  have hS : IsSemisimple A := h.isSimplyConnectedCover.isSimplyConnected.isSemisimple
  have := hS.isConnectedReductive.smooth
  have := hS.isConnectedReductive.connectedSpace
  have h1 : Z.toMul.val ≫ (p ≫ i).hom.hom = 1 :=
    congrArg (fun W : Additive (lieKernel G k) => W.toMul.val) hZ
  have hc : Z.toMul.val ∈ (center A).carrier _ :=
    (isCentral_kernelι_iff _).mp h.isCentral_kernel_comp _ _ h1
  have htop := Lie.elementCentralizerLie_eq_top_of_elementCentralizer_eq_top A Z.toMul
    (Lie.elementCentralizer_eq_top_of_mem_center_lie Z.toMul hc)
  let c := Lie.finiteCoordinates A
  let _ : LieRing (Additive (lieKernel A (CommRingCat.of k))) :=
    Lie.instAffineKernelLieRing (R := CommRingCat.of k) (A := CommRingCat.of k) A
  let _ : LieAlgebra (CommRingCat.of k) (Additive (lieKernel A (CommRingCat.of k))) :=
    Lie.instAffineKernelLieAlgebra (R := CommRingCat.of k) (A := CommRingCat.of k) A
  have hrad := Lie.semisimpleLieAlgebraCharZero k A hS
  let Z' : Additive (lieKernel A (CommRingCat.of k)) := Z
  have hcen : Z' ∈ LieAlgebra.center (CommRingCat.of k)
      (Additive (lieKernel A (CommRingCat.of k))) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro Y
    have hY := (Lie.mem_elementCentralizerLie_iff_adjointDifferential c Z.toMul Y.toMul).mp
      (htop ▸ Submodule.mem_top)
    apply (c.equiv (CommAlgCat.of (CommRingCat.of k) (CommRingCat.of k))).injective
    rw [← Lie.adjointDifferentialLieHom_apply_bracket, map_zero]
    exact hY
  have hmem := LieAlgebra.center_le_radical _ _ hcen
  rw [LieAlgebra.HasTrivialRadical.radical_eq_bot] at hmem
  exact (LieSubmodule.mem_bot _).mp hmem

end DiagramLieCoverLie

end Langlands.Endoscopy.Weighted
