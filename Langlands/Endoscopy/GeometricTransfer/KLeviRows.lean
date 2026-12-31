import Langlands.Endoscopy.GeometricTransfer.KFactorPath
import Langlands.Endoscopy.SimultaneousTransfer.FilteredImage

/-! # Localized inversion on constant terms of a real K-space -/

noncomputable section
open Filter Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open SimultaneousTransfer
open scoped RealStable
variable {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C}
  {R : ∀ e i, (C i).Rows (Z.upper e).E} {V : ∀ e, Set (Z.upper e).orbital.X}
  {v : (KOrbital.invariant C).Ray}

/-- The inversion estimate needs only the linear maps on classes. -/
theorem MatrixRay.flat (D : Z.MatrixRay R V v) (T : ∀ e, KOrbital.I C →ₗ[ℂ] (Z.upper e).SI)
    (ht : ∀ e, (Z.rows R e).IsTransfer (T e)) (x : KOrbital.I C)
    (hx : ∀ e, (Z.upper e).orbital.localize (V e) (T e x) = 0) :
    ∀ n, RayJet.coeff (v.extend x) n = 0 := by
  obtain ⟨w, hb, hw⟩ := D.coefficients
  refine RayJet.recover (v.smooth x) (fun j => (D.q j).smooth (T (D.e j) x)) w hb ?_
    (fun j => (D.q j).flat (D.«over» j) (hx _))
  have he := eventually_all.mpr fun j => (D.q j).evaluates (T (D.e j) x)
  filter_upwards [v.evaluates x, hw, D.target, he] with t hv ht' hq hg
  rw [hv, ht' T ht x]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hg j, ← hq j]

variable (Z) (G : Layers Z.diagram) (p : Z.Proper)

/-- The family of stable quotients carrying the transfers for one proper Levi.
Only the top rows of this family are used, so it has no further restrictions. -/
def leviDiagram : KDiagram (Z.components p) where
  Proper := Empty
  levi := Empty.elim
  components a := nomatch a
  constant a := nomatch a
  E := G.Fiber p
  Plus := G.Fiber p
  finiteE := by
    let _ : Finite Z.diagram.Plus := Z.finitePlus
    exact inferInstanceAs (Finite {i : Z.diagram.Plus // G.label i = some p})
  finitePlus := by
    let _ : Finite Z.diagram.Plus := Z.finitePlus
    exact inferInstanceAs (Finite {i : Z.diagram.Plus // G.label i = some p})
  top := Function.Embedding.refl _
  stable i := Z.stable i.val
  aut i := Z.aut i.val
  finiteAut i := Z.finiteAut i.val
  cont i := Z.cont i.val
  Relevant _ := Empty
  pair _ := Empty.elim
  restrict _ a := nomatch a
  Irrelevant _ := Empty
  auxiliary _ := Empty.elim
  auxRestrict _ a := nomatch a

abbrev leviTransfer (i : (Z.leviDiagram G p).E) :
    KOrbital.I (Z.components p) →ₗ[ℂ] ((Z.leviDiagram G p).upper i).SI :=
  G.transfer p i.val i.property

namespace Fibers
variable {Z G p} {s : K.points} {O : Set K.points} (F : Z.Fibers s O)
  {L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI} (H : F.Matching L) (h : F.Compatible)
  {U : Z.diagram.source.Q →ₗ[ℂ] Z.diagram.Extended}
  (comp : G.Comparison (Z.tests L).toLinearMap U) (covered : Z.diagram.Covered)

/-- The parameter sets on the Levi side are those of the extended pairs. -/
def leviLocus (G : Layers Z.diagram) (p : Z.Proper) (i : (Z.leviDiagram G p).E) :
    Set ((Z.leviDiagram G p).upper i).orbital.X :=
  (Z.stable i.val).locus (F.U i.val)

include h comp covered in
/-- Vanishing at the top forces vanishing on every extended coordinate, using
any one occurrence of that coordinate. -/
theorem extended_zero (x : KOrbital.I C) (hx : F.localTests L H (F.source.model.loc x) = 0)
    (i : Z.Plus) : (F.extended i).loc (U x i) = 0 := by
  obtain ⟨o⟩ := Z.diagram.occurrence_nonempty covered i
  have hy : U x ∈ Z.diagram.simultaneous := comp.mem_simultaneous x
  have he : Z.diagram.atPair o (Z.tests L x) = U x i := by
    exact (congrArg (Z.diagram.atPair o) (comp.top x).symm).trans
      (Z.diagram.atPair_projection ⟨U x, hy⟩ o)
  rw [← he, (F.restrictions h).occurrence_loc, F.tests_commute L H, hx, map_zero]

include h comp covered in
/-- Use a compatible elliptic matrix on the Levi to read the constant term. -/
theorem constant_flat
    (R : ∀ e i, (Z.components p i).Rows ((Z.leviDiagram G p).upper e).E)
    (ht : ∀ e, ((Z.leviDiagram G p).rows R e).IsTransfer (Z.leviTransfer G p e))
    {q : (KOrbital.invariant (Z.components p)).Ray}
    (D : (Z.leviDiagram G p).MatrixRay R (F.leviLocus G p) q)
    (x : KOrbital.I C) (hx : F.localTests L H (F.source.model.loc x) = 0) :
    ∀ n, RayJet.coeff (q.extend (Z.constant p x)) n = 0 := by
  apply D.flat (Z.leviTransfer G p) ht
  intro i
  have he := F.extended_zero H h comp covered x hx i.val
  rw [comp.levi x p i.val i.property] at he
  exact he

end Fibers
end Langlands.Endoscopy.GeometricTransfer.KDiagram
