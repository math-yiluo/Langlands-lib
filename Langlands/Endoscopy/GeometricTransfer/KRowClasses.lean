import Langlands.Endoscopy.GeometricTransfer.KClassSubgroup
import Langlands.Endoscopy.GeometricTransfer.KRegularRows

/-! # Rational class coordinates on the columns of a real matching row -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open Langlands.GroupScheme SimultaneousTransfer KFrame
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

variable {K : MW.KSpace} {C : KOrbital.Data K} (Z : KDiagram C)
  (R : ∀ e i, (C i).Rows (Z.upper e).E) (δ : Z.RegularRow R)

/-- Forget the regularity proof on a column. -/
def pointOf (q : Column K) : K.points := ⟨q.1, q.2.val⟩

/-- The full matching locus before choosing any rational representatives. -/
def rowLocus : Set K.points := {q |
  letI := (C q.1).affineHom
  q.2 ∈ (R δ.1 q.1).N.locus (Z.upper δ.1).E δ.2.val}

theorem inRow_mem {q : Column K} (hq : Z.inRow R δ q) : pointOf q ∈ Z.rowLocus R δ := by
  let := (C q.1).affineHom
  exact ((R δ.1 q.1).R ⟨δ.2.val, δ.2.property q.1⟩).classes.mem ⟨q.2, hq⟩

theorem inRow_covers (q : K.points) (hq : q ∈ Z.rowLocus R δ) :
    ∃ x : Column K, Z.inRow R δ x ∧ Rational K (pointOf x) q := by
  rcases q with ⟨i, q⟩
  let := (C i).affineHom
  obtain ⟨x, hx⟩ := ((R δ.1 i).R ⟨δ.2.val, δ.2.property i⟩).classes.covers q hq
  exact ⟨⟨i, x.val⟩, x.property, (rational_iff K i x.val.val q).mpr hx⟩

theorem inRow_separates {x y : Column K} (hx : Z.inRow R δ x) (hy : Z.inRow R δ y)
    (h : Rational K (pointOf x) (pointOf y)) : x = y := by
  rcases x with ⟨i, x⟩
  rcases y with ⟨j, y⟩
  have hij : j = i := by
    obtain ⟨b, hb⟩ := h
    exact congrArg Sigma.fst hb
  subst j
  let := (C i).affineHom
  have he := ((R δ.1 i).R ⟨δ.2.val, δ.2.property i⟩).classes.separates
    ⟨x, hx⟩ ⟨y, hy⟩ ((rational_iff K i x.val y.val).mp h)
  exact congrArg (Sigma.mk i) (congrArg Subtype.val he)

variable {p : K.points}

/-- The component matching loci, including any empty ones, are the intersections
of the components with the geometric orbit of `p`. -/
def OverOrbit (p : K.points) : Prop := ∀ q, q ∈ Z.rowLocus R δ ↔ K.Conjugate p q

variable {Z R δ} (h : Z.OverOrbit R δ p)

namespace OverOrbit

/-- Regard a chosen column as an element of the geometric orbit. -/
def point (h : Z.OverOrbit R δ p) (x : {q // Z.inRow R δ q}) : GeometricOrbit K p :=
  ⟨pointOf x.val, (h _).mp (Z.inRow_mem R δ x.property)⟩

/-- The component representatives constitute one transversal over the K-space. -/
def classes (h : Z.OverOrbit R δ p) : {q // Z.inRow R δ q} ≃ CentralCocycle.Class K p :=
  transversalEquiv h.point (fun x y hxy => Subtype.ext
    (Z.inRow_separates R δ x.property y.property hxy)) (by
      intro q
      obtain ⟨x, hx, he⟩ := Z.inRow_covers R δ q.val ((h _).mpr q.property)
      exact ⟨⟨x, hx⟩, he⟩)

/-- Two such rows with different representatives have canonically corresponding columns. -/
def reindex (h : Z.OverOrbit R δ p) {ε : Z.RegularRow R} (g : Z.OverOrbit R ε p) :
    {q // Z.inRow R δ q} ≃ {q // Z.inRow R ε q} := h.classes.trans g.classes.symm

theorem reindex_eq_iff {ε : Z.RegularRow R} (g : Z.OverOrbit R ε p)
    (x : {q // Z.inRow R δ q}) (y : {q // Z.inRow R ε q}) :
    h.reindex g x = y ↔ Rational K (pointOf x.val) (pointOf y.val) := by
  change g.classes.symm (h.classes x) = y ↔ _
  rw [Equiv.symm_apply_eq]
  exact label_eq_iff (h.point x) (g.point y)

variable (m : RegularModel (K.θ p.1) p.2) (hθ : FiniteGeometricOuterOrder (K.θ p.1))

/-- Full centralizer cohomology coordinates on the actual columns of the row. -/
def coordinates (h : Z.OverOrbit R δ p) (m : RegularModel (K.θ p.1) p.2)
    (hθ : FiniteGeometricOuterOrder (K.θ p.1)) : {q // Z.inRow R δ q} ≃ classSubgroup m hθ :=
  h.classes.trans (subgroupEquiv m hθ)

theorem coordinates_reindex {ε : Z.RegularRow R} (g : Z.OverOrbit R ε p)
    (x : {q // Z.inRow R δ q}) :
    g.coordinates m hθ (h.reindex g x) = h.coordinates m hθ x := by
  simp only [reindex, coordinates, Equiv.trans_apply, Equiv.apply_symm_apply]

/-- Read these coordinates in any injective enumeration of the columns. -/
def enumerate (h : Z.OverOrbit R δ p) (m : RegularModel (K.θ p.1) p.2)
    (hθ : FiniteGeometricOuterOrder (K.θ p.1)) {I : Type*} (a : I → Column K)
    (ha : Function.Injective a) (hr : ∀ q, Z.inRow R δ q ↔ q ∈ Set.range a) :
    I ≃ classSubgroup m hθ :=
  ((Equiv.ofInjective a ha).trans (Equiv.subtypeEquivRight fun q => (hr q).symm)).trans
    (h.coordinates m hθ)

end OverOrbit
end Langlands.Endoscopy.GeometricTransfer.KDiagram
