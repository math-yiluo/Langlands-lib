import Langlands.Endoscopy.Weighted.DiagramForwardRestrictedClasses
import Langlands.Endoscopy.Weighted.DiagramRestrictedClassesProof

/-! # Rational classes under the forward Weyl comparison -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory GroupScheme LocalDuality RationalLie MulAction
open Nonstandard CentralProjection
open scoped _root_.CategoryTheory.MonObj TensorProduct

open private DiagramRestrictedClassesProof.eval_push DiagramRestrictedClassesProof.compare_levi from
  Langlands.Endoscopy.Weighted.DiagramRestrictedClassesProof

namespace DiagramForwardRestrictedClassesProof

open DiagramInnerClassProof DiagramLieCoverTorus DiagramLieCoverClass DiagramLeviCoverProof
  StableToralClassProof

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {m a h b g p n r s : DiagramPinned F K} {L : DiagramLieData m a h b g}
  {I : DiagramInnerData L p} {D : DiagramShiftData I n} {E : DiagramForwardEllipticFace I r}

/-- Inclusion takes the smaller toral vector to the Weyl translate specified by the
elliptic face. A geometric conjugator for the smaller class maps to one for this translate. -/
private theorem maps_class (E : DiagramForwardEllipticFace I r) (t : ToralPoint h.datum K)
    (x : K ⊗[ℤ] r.datum.Y) (hx : E.small.point t = diagramToralPoint r.datum K x) :
    Set.MapsTo (Lie.targetMapLinear E.face.incl F)
      (stableToralClass r.pin (E.small.point t)) (stableToralClass p.pin (I.point t)) := by
  let y := E.face.push.toLinearMap.baseChange K x
  have ho : toralOrbit Set.univ (I.point t) =
      toralOrbit Set.univ (diagramToralPoint p.datum K y) := by
    apply toralOrbit_eq_iff.mpr
    refine ⟨_, weightHom_mem_leviWeyl p.pin E.w, ?_⟩
    ext χ
    dsimp only [y]
    rw [DiagramRestrictedClassesProof.eval_push, ← hx]
    change t (I.pull (E.w.val.weightEquiv.symm χ)) = t (E.small.pull (E.face.pull χ))
    rw [E.pull]
  intro X hX
  apply mem_of_orbit_eq p.pin _ ho.symm
  obtain ⟨u, hu⟩ := (mem_iff_vec r.pin _ X).mp hX
  refine (mem_iff_vec p.pin _ _).mpr ⟨u ≫ E.face.incl.hom.hom, ?_⟩
  dsimp only [y]
  rw [lieKernelMapLinear_targetMapLinear, adjoint_target, hu, hx, vec_torus E.face.torus]

/-- The two transported central terms agree after inclusion, since their extensions
are the same geometric toral vector. -/
private theorem center_eq (T : DiagramForwardRestrictedShift D E s) {w : DiagramCenter K g.datum}
    {Z : s.lie} {Z' : n.lie} (hZ : IsDiagramCentralLie s.pin (T.small.center.baseChange K w) Z)
    (hZ' : IsDiagramCentralLie n.pin (D.center.baseChange K w) Z') :
    Lie.targetMapLinear T.face.incl F Z = Z' := by
  have hc : T.face.push.toLinearMap.baseChange K
      ((centralLattice s.datum).subtype.baseChange K (T.small.center.baseChange K w)) =
      (centralLattice n.datum).subtype.baseChange K (D.center.baseChange K w) := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
    exact DiagramLeviShiftProof.baseChange_comm T.center w
  apply Lie.lieKernelMapLinear_base_injective F K n.group
  rw [lieKernelMapLinear_targetMapLinear, central_eq hZ, central_eq hZ', diagramCentralVector,
    ← vec_torus T.face.torus, hc]
  rfl

private theorem shift_square (T : DiagramForwardRestrictedShift D E s) (Z : s.lie) (X : r.lie) :
    Lie.targetMapLinear T.face.incl F (T.small.shift Z X) =
      D.shift (Lie.targetMapLinear T.face.incl F Z) (Lie.targetMapLinear E.face.incl F X) := by
  rw [DiagramShiftData.shift, DiagramShiftData.shift, map_add, ← targetMapLinear_comp,
    ← targetMapLinear_comp, T.square]

end DiagramForwardRestrictedClassesProof

open DiagramForwardRestrictedClassesProof

/-- The elliptic restriction identifies rational classes on the covering Lie
algebras, including the transporters measured by the central shifts. -/
theorem diagramForwardRestrictedClasses : DiagramForwardRestrictedClassesStatement := by
  intro F K _ _ _ _ _ m a h b g p n r s L I D E T hqs u v w hreg Zbar hZbar U hU
  unfold DiagramForwardRestrictedShift.IdentifiesClasses
  intro C B j i inc
  obtain ⟨hpoint, -, -, hsmall⟩ := (diagramInnerClass E.small).2.2 u v w hreg
  obtain ⟨-, hC, hne, -⟩ := hsmall hU
  obtain ⟨-, -, -, hbig⟩ := (diagramInnerClass I).2.2 u v w hreg
  have hB := (hbig hU).2.1
  have hCB : Set.MapsTo j C B := by
    change C = _ at hC
    change B = _ at hB
    rw [hC, hB]
    exact maps_class E _ _ hpoint
  have hnonempty : C.Nonempty := hne hqs
  obtain ⟨-, ⟨Z, hZ, -⟩, hs⟩ := diagramLeviShift T.small u v w hreg Zbar hZbar hU
  obtain ⟨hregn, ⟨Z', hZ', -⟩, hn⟩ := diagramLeviShift D u v w hreg Zbar hZbar hU
  obtain ⟨hcs, hf, hV, -⟩ := hs Z hZ
  have hiZ : i Z = Z' := center_eq T hcs (hn Z' hZ').1
  subst Z'
  obtain ⟨-, hd, hW, -⟩ := hn (i Z) hZ'
  refine ⟨hnonempty, hCB, Z, hZ, hZ', ?_⟩
  intro f d
  have hsq : ∀ X, i (f X) = d (j X) := shift_square T Z
  have hmap : Set.MapsTo i (f '' C) (d '' B) := by
    rintro _ ⟨X, hX, rfl⟩
    exact ⟨j X, hCB hX, (hsq X).symm⟩
  have hVe : f '' C = stableToralClass s.pin (T.small.point u v w) := hf.image_eq
  have hWe : d '' B = stableToralClass n.pin (D.point u v w) := hd.image_eq
  obtain ⟨ht, ho, hr⟩ := DiagramRestrictedClassesProof.compare_levi
    T.face (f '' C) (d '' B) (hnonempty.image f) hmap
    hregn hWe (by rw [hVe]; exact hV) (by rw [hWe]; exact hW)
  refine ⟨hsq, ?_, ?_, ?_⟩
  · intro X hX X' hX' k
    rw [← hsq, ← hsq]
    exact ht _ ⟨X, hX, rfl⟩ _ ⟨X', hX', rfl⟩ k
  · intro Y hY
    obtain ⟨_, ⟨X, hX, rfl⟩, k, hk⟩ := ho _ ⟨Y, hY, rfl⟩
    exact ⟨X, hX, k, by rw [← hsq]; exact hk⟩
  · intro J X hX
    have heq : (fun l => i (f (X l))) = (fun l => d (j (X l))) := funext fun l => hsq (X l)
    rw [← heq]
    exact hr J (fun l => f (X l)) hX

end Langlands.Endoscopy.Weighted
