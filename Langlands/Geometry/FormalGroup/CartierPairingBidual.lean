import Langlands.Geometry.FormalGroup.CartierPairingReductionProof
import Langlands.Geometry.FormalGroup.CartierSeriesComparison
import Langlands.Geometry.FormalGroup.CartierTorsionEmbeddingProof
import Langlands.Geometry.FormalGroup.DieudonneCovectorGeneralFiniteLength
import Langlands.Algebra.PerfectFieldWittCovectorProof

/-! # Biduality and the length bound for the Cartier comparison -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
universe u
namespace Langlands.DieudonneCovectors.CartierDual
open GroupScheme.AffineCoordinates GroupScheme.Cartier.FiniteDual CartierSeries
attribute [local instance] coordinateCharP coordCocomm coordFinite

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
local notation "PG" => FinitePGroupScheme p k
local notation "W" => WittVector p k
local notation "A[" T "]" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))
local notation "D[" T "]" => CommHopfAlgCat.of (CommRingCat.of k) (Dual k A[T])
local notation "M[" T "]" => (ofGroupScheme p k (FinitePGroupScheme.G T))

private def dualCoordIso (T : PG) : D[T] ≅ A[T.dual] :=
  (hopfSpec.fullyFaithful.preimageIso (X := op A[T.dual]) (Y := op D[T])
    (hopfSpecIso T.dual.G.toGrp)).unop

omit [Fact p.Prime] [CharP k p] [PerfectRing k p] in
private theorem coord_inv_hom (T : PG) (z : A[T.dual]) :
    (dualCoordIso p k T).hom.hom ((dualCoordIso p k T).inv.hom z) = z := by
  change ((dualCoordIso p k T).inv ≫ (dualCoordIso p k T).hom).hom z = z
  rw [Iso.inv_hom_id]
  rfl

private def bidualCoordinates (T : PG) : A[T.dual.dual] →ₐc[k] A[T] :=
  (bidualEquiv k A[T]).symm.toBialgHom.comp
    ((dualBialgHom (dualCoordIso p k T).hom.hom).comp (dualCoordIso p k T.dual).inv.hom)

/-- The linear map on actual primitive covectors induced by inverse Cartier biduality
on coordinate algebras. -/
def primitiveBidual (T : PG) : M[T.dual.dual] →ₗ[W] M[T] :=
  DieudonneCovectors.map p k (bidualCoordinates p k T)

theorem primitiveBidual_injective (T : PG) : Function.Injective (primitiveBidual p k T) := by
  apply DieudonneCovectors.map_injective
  have hinv : Function.Injective (dualCoordIso p k T.dual).inv.hom :=
    Function.LeftInverse.injective (coord_inv_hom p k T.dual)
  have hd : Function.Injective (dualBialgHom (dualCoordIso p k T).hom.hom) := by
    intro x y he
    apply WithConv.ext
    apply LinearMap.ext
    intro z
    have h := congrArg (fun f : Dual k (Dual k A[T]) => f ((dualCoordIso p k T).inv.hom z)) he
    rw [dualBialgHom_apply, dualBialgHom_apply, coord_inv_hom] at h
    exact h
  exact (bidualEquiv k A[T]).symm.injective.comp (hd.comp hinv)

private theorem moduleTorsion (T : PG) : Module.IsTorsion W M[T] := by
  obtain ⟨n, hn⟩ := T.killed
  intro x
  exact ⟨⟨(p : W)^n, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero n (WittVector.p_nonzero p k))⟩,
    pow_smul_eq_zero_of_group_nsmul_eq_zero p k T.G n hn x⟩

/-- Comparison applied to the dual gives the reverse length inequality via biduality. -/
theorem dual_length_le (h : HasInjectiveComparison p k) (T : PG) :
    Module.length W M[T.dual] ≤ Module.length W M[T] := by
  obtain ⟨b, hb, _⟩ := h
  obtain ⟨e, _⟩ := WittCovector.perfectFieldCovector p k
  obtain ⟨hnoeth, _⟩ := isFiniteLength_iff_isNoetherian_isArtinian.mp
    (finiteLength_of_finitePTorsion_groupScheme p k T.dual)
  obtain ⟨g, hg⟩ := torsionEmbedding W M[T.dual] (moduleTorsion p k T.dual)
  let e' : (M[T.dual] →ₗ[W] WittCovector.EventuallyZero p k k) ≃ₗ[W] _ := e.congrRight
  apply (Module.length_le_of_injective g hg).trans
  rw [← e'.length_eq]
  exact (Module.length_le_of_injective _ (hb T.dual)).trans
    (Module.length_le_of_injective _ (primitiveBidual_injective p k T))

/-- Affine point reconstruction suffices for the primitive Cartier pairing. -/
theorem pairing_of_reconstruction (h : PrimitiveAffinePointReconstructionStatement p k) :
    PrimitiveCartierPairingStatement p k := by
  have hc := seriesComparison p k h
  exact pairingReduction p k (torsionEmbedding W) (WittCovector.perfectFieldCovector p k)
    (fun T => ⟨finiteLength_of_finitePTorsion_groupScheme p k T, dual_length_le p k hc T⟩) hc

end Langlands.DieudonneCovectors.CartierDual
