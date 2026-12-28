import Langlands.Endoscopy.LieKernel.OrdinaryRoots
import Langlands.Endoscopy.LieTrace.OrdinaryUnit
import Langlands.Endoscopy.TransferFactor.WeilRootCorrespondenceProof
import Langlands.Endoscopy.TransferFactor.DeltaIIITwoTransport
import Langlands.LinearAlgebra.RootDatumTranspose

/-! # Root compatibility from the pinned dual groups in ordinary Lie endoscopy -/

namespace Langlands.Endoscopy.LieTrace.OrdinaryContext

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open LocalDuality Data Parameter Generic TransferFactor TransferFactor.Weil.RootCorrespondence
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G S H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom S.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType S.X.hom] [LocallyOfFiniteType H.X.hom]

/-- Realize the compatible splittings by pinned complex dual groups, including
identifications of their full based root data. -/
structure HasPinnedDualGroups (C : OrdinaryContext K G S H) : Prop where
  ambient : ∃ (A : Cover.PinnedDualGroup C.pinS.toSplitPinning.rootDatum
      C.pinS.toSplitPinning.base C.L), ∃ s,
    IsLGroupSplitting C.L.group C.pinS (MonoidHom.id _) A.torusEmbedding A.rootEmbedding s ∧
    IsCompatibleDualTori C.pinS C.pinH A.torusEmbedding C.jH C.ell.toAddMonoidHom
  endoscopic : ∃ (hc : IsConnected ((fun g => (g, (1 : K ≃ₐ[F] K))) ⁻¹'
      (C.datum.group : Set (ComplexGL C.L.untwisted.n × (K ≃ₐ[F] K)))))
      (B : Cover.PinnedDualGroup C.pinH.toSplitPinning.rootDatum C.pinH.toSplitPinning.base
        ⟨C.L.untwisted.n, C.datum.group, hc⟩), ∃ s,
    C.jH = B.torusEmbedding ∧
    IsLGroupSplitting C.datum.group C.pinH (MonoidHom.id _) C.jH B.rootEmbedding s

/-- An endoscopic reflection is realized in the ambient normalizer. The invariant
root form therefore determines its root functional from the matched coroot. -/
theorem HasPinnedDualGroups.carriesRoots {C : OrdinaryContext K G S H}
    (h : C.HasPinnedDualGroups) : C.CarriesRoots := by
  intro j
  obtain ⟨A, _, ha, hc⟩ := h.ambient
  obtain ⟨_, B, _, hj, _⟩ := h.endoscopic
  have := B.affine
  have := A.affine
  obtain ⟨i, hi⟩ := exists_coroot_eq _ _ C.ell.toAddMonoidHom hc.positive j
  refine ⟨i, hi, fun y => ?_⟩
  obtain ⟨n, σ, hn, hσ⟩ := B.pinning.isRootDatum.2.2 (B.datum.indexEquiv.symm j)
  obtain ⟨w, hw, hwy⟩ := exists_weylGroup_of_normalizingPoint A B C.ell.toAddMonoidHom
    C.datum.le (fun t => (DFunLike.congr_fun hj.symm _).trans (hc.torus t))
    ha.1.centralizer_le hn _
    (weightEquiv_characterAut_of_reflection B hσ)
  have := Fintype.ofFinite A.pinning.rootIndex
  exact (pairing_eq_of_equiv _ _ _ A.datum C.ell.toAddMonoidHom hi hw hwy y).symm

/-- For the quasi-split context the two realization conditions suffice for
the full duality hypothesis of the ordinary unit identity. -/
theorem hasPinnedDualGroups_iff_pinnedDuality {C : OrdinaryContext K G G H} :
    C.HasPinnedDualGroups ↔ C.PinnedDuality := by
  refine ⟨fun h => ⟨h.ambient, h.endoscopic, ?_⟩, fun h => ⟨h.ambient, h.endoscopic⟩⟩
  intro j
  obtain ⟨i, hi, he⟩ := h.carriesRoots j
  exact ⟨i, hi, fun y => (he y).symm⟩

open Langlands.LinearAlgebra.RootDatumTranspose in
/-- Transporting both lattices converts the evaluation condition into the
root subpairing used for transfer factors. -/
theorem carriesRoots_iff_isRootSubpairing (C : OrdinaryContext K G S H) :
    C.CarriesRoots ↔ ∃ eX, IsRootSubpairing C.pinS.toSplitPinning.rootDatum
      (pairingTransport C.pinH.toSplitPinning.rootDatum (Equiv.refl _) eX C.ell) := by
  let PH := C.pinH.toSplitPinning.rootDatum
  let PS := C.pinS.toSplitPinning.rootDatum
  constructor
  · intro h
    let T := transpose PH PS C.ell
    let eX := T.symm.toAddEquiv
    refine ⟨eX, ?_, ?_⟩
    · ext a b
      obtain ⟨x, rfl⟩ := eX.surjective a
      obtain ⟨y, rfl⟩ := C.ell.surjective b
      rw [pairingTransport_toLinearMap]
      exact (congrArg (fun z => PH.toLinearMap z y) (T.apply_symm_apply x)).symm.trans
        (pairing_transpose PH PS C.ell (eX x) y)
    · intro i
      obtain ⟨j, hj, he⟩ := h i
      refine ⟨j, ?_, hj⟩
      change T.symm (PH.root i) = PS.root j
      exact T.symm_apply_eq.mpr (transpose_eq PH PS C.ell he).symm
  · rintro ⟨eX, h⟩ i
    obtain ⟨j, hj, hc⟩ := h.root i
    refine ⟨j, hc, fun y => ?_⟩
    change eX (PH.root i) = PS.root j at hj
    have he := pairingTransport_toLinearMap PH (Equiv.refl _) eX C.ell (PH.root i) y
    rw [h.pairing, hj] at he
    exact he.symm

end Langlands.Endoscopy.LieTrace.OrdinaryContext
