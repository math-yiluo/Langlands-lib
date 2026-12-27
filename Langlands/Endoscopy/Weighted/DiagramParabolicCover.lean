import Langlands.Endoscopy.Weighted.DiagramCoverChamber
import Langlands.Endoscopy.Weighted.DiagramPinnedCover
import Langlands.Endoscopy.Weighted.DiagramDoubleFibre
import Langlands.Endoscopy.Weighted.DiagramUnramifiedDifferentialProof
import Langlands.Endoscopy.Weighted.DiagramUnramifiedCoordinatesProof

/-! # Parabolic lifts from a pinned cover and the centralizer root test -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalDuality Nonstandard
open Langlands.LinearAlgebra.DominantTriangular

section Cover

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {s a h b g v : DiagramPinned F K} {L : DiagramLieData s a h b g}

/-- A pinned realization of the upper cover with the ambient orbit representatives
of the table. The twist preserves the original base. -/
structure DiagramParabolicCover (L : DiagramLieData s a h b g) (v : DiagramPinned F K) where
  π : v.group ⟶ g.group
  κ : RootPairing.Equiv L.E.datum v.datum.datum
  index : v.datum.I ≃ g.datum.I
  cover : IsDiagramLieCover v.pin g.pin π (L.C.e.comp κ.coweightEquiv.toLinearMap) index
  based : ∀ i, i ∈ v.datum.simple ↔ index i ∈ g.datum.simple
  folding : DiagramFolding L.C
  positive : ∀ j ∈ g.datum.simple, ∃ α, L.D.datum.root α ∈ positiveCone L.D.datum L.D.base ∧
    g.datum.datum.root' j = (L.D.datum.root' α).comp L.C.g
  twist : L.T.θ.indexEquiv '' L.D.simple = L.D.simple
  indivisible : ∀ i, ¬DiagramHasHalfRoot L.C (L.P.ambient i)
  period : ∀ i, Function.minimalPeriod L.T.θ.indexEquiv (L.P.ambient i) = L.P.d i

namespace DiagramParabolicCover

variable (q : DiagramParabolicCover L v)

/-- The pinned covers determine both coroot maps. The signed test for the
centralizer determines which of the orbit representatives are multipliable. -/
def rootCover {ε : s.datum.X →+ Additive Kˣ}
    (hc : HasDiagramCentralizerRoots L.C ε) : DiagramRootCover L.C where
  idx := q.κ.indexEquiv.trans q.index
  root k y := by
    refine (q.κ.root'_coweightEquiv k y).symm.trans ?_
    refine (q.cover.roots (q.κ.indexEquiv k) (q.κ.coweightEquiv.symm y)).symm.trans ?_
    exact congrArg (fun z => g.datum.datum.root' (q.index (q.κ.indexEquiv k)) (L.C.e z))
      (q.κ.coweightEquiv.apply_symm_apply y)
  coroot k := by
    have e : q.κ.coweightEquiv (v.datum.datum.coroot (q.κ.indexEquiv k)) =
        L.E.datum.coroot k := by
      rw [RootPairing.Equiv.coweightEquiv_apply, RootPairing.Hom.coroot_coweightMap_apply,
        Equiv.symm_apply_apply]
    exact (congrArg L.C.e e.symm).trans (q.cover.coroots (q.κ.indexEquiv k))
  second k := (L.C.h.apply_symm_apply _).symm.trans (congrArg L.C.h (L.secondCover.coroots k))
  row i := by
    obtain ⟨χ, hχ, -⟩ := DiagramAmbientRegular.existsUnique_norm L.T (L.P.ambient i)
    let o : DiagramRootOrbit L.C :=
      ⟨_, q.indivisible i, χ, hχ, fun _ e => L.C.double_period q.twist e⟩
    exact ⟨o, rfl, q.period i, DiagramRootCover.multipliable q.folding hc i o rfl (q.period i)⟩

/-- Lift the parabolic direction for any evaluation giving the specified
ambient connected centralizer. -/
def ofRoots {ε : s.datum.X →+ Additive Kˣ}
    (hc : HasDiagramCentralizerRoots L.C ε) : DiagramParabolicLift L v where
  π := q.π
  e := q.κ.coweightEquiv.symm
  index := q.index
  cover := q.cover
  based := q.based
  roots := q.rootCover hc
  folding := q.folding
  positive := q.positive

end DiagramParabolicCover
end Cover

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type u}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s a h b g v : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s a h b g} {C : DiagramReferenceCoordinates D L.D s.datum}

/-- Recover the parabolic lift from the original torus coordinates and
the group-side root tests at the reference point. -/
def DiagramParabolicCover.lift (q : DiagramParabolicCover L v)
    (hp : C.projection = L.T.π) {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    (hr : DiagramReferenceRegular L C Q.coordinate.ν gamma) : DiagramParabolicLift L v :=
  let P := Classical.choice (diagramUnramifiedCoordinates Q C)
  let R := Classical.choice (diagramUnramifiedDifferential P)
  q.ofRoots (DiagramReferenceRegular.regular R hp hr).1

end Langlands.Endoscopy.Weighted
