import Langlands.Endoscopy.Weighted.DiagramForwardShiftRestrictionProof

/-! # Restriction for the transpose convention on cocharacters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard

namespace DiagramShiftRestrictionProof

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p n r : DiagramPinned F K} {L : DiagramLieData m a h b g}
  {I : DiagramInnerData L p} (E : DiagramEllipticFace I r)

theorem root_transpose {A : BasedDatum.{0,0,0}} (u : A.datum.Aut) (i : A.I) (y : A.Y) :
    A.datum.root' i (u.coweightEquiv y) = A.datum.root' (u.indexEquiv i) y := by
  have h := u.root'_coweightEquiv i (u.coweightEquiv y)
  rw [LinearEquiv.symm_apply_apply] at h
  exact h.symm

/-- On the face, the inner and ambient comparisons force the same root
whether read with the permutation or its inverse. -/
theorem index_eq (i : r.datum.I) :
    E.w.val.indexEquiv (E.face.index i) = E.w.val.indexEquiv.symm (E.face.index i) := by
  apply p.datum.datum.root.injective
  apply p.datum.datum.toPerfPair.injective
  apply LinearMap.ext
  intro y
  obtain ⟨z, rfl⟩ := I.inner.surjective y
  change p.datum.datum.root' (E.w.val.indexEquiv (E.face.index i)) (I.inner z) =
    p.datum.datum.root' (E.w.val.indexEquiv.symm (E.face.index i)) (I.inner z)
  rw [← root_transpose (A := p.datum), ← E.inner,
    ← DiagramForwardShiftRestrictionProof.face_root E.face,
    E.small.ambientRoot, E.ambient, I.ambientRoot]

/-- Dualizing the inner comparison determines the pullback of characters. -/
theorem pull (x : p.datum.X) :
    E.small.pull (E.face.pull x) = I.pull (E.w.val.weightEquiv x) := by
  apply h.datum.datum.toPerfPair.injective
  apply LinearMap.ext
  intro y
  change h.datum.datum.toLinearMap (E.small.pull (E.face.pull x)) y =
    h.datum.datum.toLinearMap (I.pull (E.w.val.weightEquiv x)) y
  rw [E.small.pairing, I.pairing, E.face.pairing, E.inner, RootPairing.Equiv.toLinearMap_weightEquiv]

/-- Inverting the Weyl element realizes the given cocharacter comparison
as a forward action, with the same face and inner data. -/
def forward : DiagramForwardEllipticFace I r where
  w := E.w⁻¹
  ν := E.ν
  dominant := E.dominant
  fixed := E.fixed
  face := E.face
  small := E.small
  inner y := by
    rw [E.inner, eq_comm, LinearEquiv.symm_apply_eq]
    exact (E.w.val.coweightEquiv.symm_apply_apply _).symm
  pull x := by
    rw [pull E]
    apply congrArg I.pull
    rw [eq_comm, LinearEquiv.symm_apply_eq]
    exact (E.w.val.weightEquiv.symm_apply_apply _).symm
  roots i := by
    change E.face.index (E.small.index i) = E.w.val.indexEquiv.symm (I.index i)
    rw [Equiv.eq_symm_apply, index_eq, E.roots, Equiv.symm_apply_apply]
  ambient i := by
    change E.small.ambient i = I.ambient (E.w.val.indexEquiv (E.face.index i))
    rw [index_eq, E.ambient]
  centralizer := E.centralizer
  elliptic := E.elliptic

end DiagramShiftRestrictionProof

/-- Restriction for a face whose cocharacter comparison uses the transpose. -/
theorem diagramShiftRestriction : DiagramShiftRestrictionStatement := by
  intro F K _ _ _ _ _ m a h b g p n r L I D E hD hn
  obtain ⟨s, ⟨S⟩⟩ := diagramForwardShiftRestriction D (DiagramShiftRestrictionProof.forward E) hD hn
  refine ⟨s, ⟨⟨S.face, S.cochar, S.small, S.square, S.preimage, S.roots, S.w⁻¹, ?_, S.inner,
    S.center⟩⟩⟩
  intro i
  change S.w.val.indexEquiv.symm (D.index i) = D.index (E.w.val.indexEquiv i)
  rw [Equiv.symm_apply_eq, S.perm]
  exact congrArg D.index (E.w.val.indexEquiv.symm_apply_apply i).symm

end Langlands.Endoscopy.Weighted
