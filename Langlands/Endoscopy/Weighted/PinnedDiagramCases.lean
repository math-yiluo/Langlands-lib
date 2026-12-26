import Langlands.Endoscopy.Weighted.PinnedCompactDescent
import Langlands.Endoscopy.Weighted.DiagramLocusEquiv
import Langlands.Endoscopy.Weighted.DiagramJordanProof
import Langlands.Endoscopy.Weighted.DiagramPinnedOriginProof
import Langlands.Endoscopy.Weighted.DiagramUnramifiedProof
import Langlands.Endoscopy.Weighted.DiagramWeylLangProof
import Langlands.Endoscopy.Weighted.TorsionCoordinates

/-! # Rational diagram cases at the original pinned row -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts

attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

universe a b d e v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

local notation "Ω" => SeparableClosure F
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

namespace PinnedLevi
open Langlands.Geometry.Building TwistedConjugacy
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineEndo affineFixed

/-- The origin correction at the reference torus of the pinned Levi. -/
def rootCorrection (J : PinnedLevi T E) (L : PinnedField T) (R : ReferenceRoots T) : Correction L :=
  J.correctionOfRoots L diagramPinnedOrigin R

namespace GeometricTarget
open CentralProjection Nonstandard RationalLie

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (W : GeometricTarget J C) (j : P.L.rows.regular)

local notation "γ₀" => W.point (P.L.q j.val)
variable (hp : D.HasPinning) (row : W.Row j)

/-- The frame model recovered from the pinned row. -/
def frames (hp : D.HasPinning) := W.target diagramExistence hp hp.fixedRegularDirection

include row in
theorem regular_of_match (h : (P.locus j).Nonempty) : Nonempty (RegularDiagramFibre C.O γ₀) := by
  rw [W.locus j row] at h
  obtain ⟨_, x, hx, rfl⟩ := h
  obtain ⟨k, hk⟩ := row.test x hx
  exact W.regular _ ⟨k, x, hk⟩

/-- Convert a rational diagram point to a point in the original row. -/
def rowPoint (hp : D.HasPinning) (row : W.Row j) (δ : C.O.diagramLocus γ₀) : P.locus j :=
  (Equiv.subtypeEquivRight (Set.ext_iff.mp (W.locus j row).symm))
    ((W.frames hp).model.diagramPoint j δ)

/-- The row equivalence also handles the empty case without a regular lift. -/
def rowEquiv (hp : D.HasPinning) (row : W.Row j) : C.O.diagramLocus γ₀ ≃ P.locus j :=
  Equiv.ofBijective (W.rowPoint j hp row) (by
    by_cases h : (P.locus j).Nonempty
    · obtain ⟨f⟩ := W.regular_of_match j row h
      exact (((W.frames hp).model.diagramEquiv j hp f).trans
        (Equiv.subtypeEquivRight (Set.ext_iff.mp (W.locus j row).symm))).bijective
    · have hn : ∀ x : P.locus j, False := fun x => h ⟨x, x.property⟩
      exact ⟨fun x => (hn (W.rowPoint j hp row x)).elim, fun x => (hn x).elim⟩)

theorem rowEquiv_conjugate (δ δ' : C.O.diagramLocus γ₀) :
    (space T).IsConjugate (twistRationalMap F D.G).range δ.val δ'.val ↔
      P.R.space.IsConjugate P.M (W.rowEquiv j hp row δ).val (W.rowEquiv j hp row δ').val :=
  (W.frames hp).model.diagramPoint_conjugate_iff j δ δ'

include hp row in
theorem row_representatives :
    MatchingRepresentatives (space T) (twistRationalMap F D.G).range (C.O.diagramLocus γ₀)
      (fun k => J.geometric C.O (P.L.p (P.index j k))) :=
  (W.frames hp).model.diagram_representatives j (W.locus j row).ge

include hp row in
theorem diagram_empty_iff : C.O.diagramLocus γ₀ = ∅ ↔ P.locus j = ∅ := by
  rw [← Set.not_nonempty_iff_eq_empty, ← Set.not_nonempty_iff_eq_empty,
    ← Set.nonempty_coe_sort, ← Set.nonempty_coe_sort]
  exact not_congr (W.rowEquiv j hp row).nonempty_congr

theorem noncompact_diagram (hn : ¬ IsCompactElement γ₀) :
    (∀ δ : C.O.diagramLocus γ₀, ∀ g,
      P.R.space.conj g (W.rowEquiv j hp row δ).val ∉ P.R.coset) ∧
    (∀ k, (P.sums j).integral k = 0) ∧ (P.sums j).transferred = 0 := by
  obtain ⟨excl, hz⟩ := W.noncompact j hn
  refine ⟨fun δ => ?_, hz⟩
  have h := (W.locus j row).le (W.rowEquiv j hp row δ).property
  obtain ⟨x, hx, he⟩ := h
  rw [← he]
  exact excl x hx

include hp row in
theorem no_torsion_diagram (Q : DiagramJordan D γ₀) (hε : C.O.diagramLocus Q.ε = ∅) :
    C.O.diagramLocus γ₀ = ∅ ∧ W.geometric.matchingLocus j = ∅ ∧ P.locus j = ∅ ∧
      IsEmpty (P.Rep j) ∧ P.L.rows.coeff j = 0 ∧ (P.sums j).transferred = 0 := by
  have h := ((diagramRemoval C.O _).2 _ _ Q.product Q.commute Q.compact Q.centralizer
    Q.rational Q.top Q.torsion).2 hε
  have hl := (W.diagram_empty_iff j hp row).mp h
  exact ⟨h, (W.locus j row).symm.trans hl, hl, GeometricLevi.zero_of_empty j hl⟩

/-- A change of representative, an integral unramified diagram and an
ambient centralizer of its actual torsion point. -/
structure PositionedDiagram (Q : DiagramJordan D γ₀) where
  representative : IntegralRepresentative C.O Q
  diagram : DiagramUnramified C.O representative.J.ε
  base : Base J diagram

include hp row in
theorem compact_diagram (ht : TorsionCoordinatesStatement) (hn : D.HasRootNorms)
    (hc : IsCompactElement γ₀) :
    (C.O.diagramLocus γ₀ = ∅ ∧ W.geometric.matchingLocus j = ∅ ∧ P.locus j = ∅ ∧
      IsEmpty (P.Rep j) ∧ P.L.rows.coeff j = 0 ∧ (P.sums j).transferred = 0) ∨
    ∃ (f : RegularDiagramFibre C.O γ₀) (Q : DiagramJordan D γ₀),
      (C.O.diagramLocus γ₀).Nonempty ∧ (C.O.diagramLocus Q.ε).Nonempty ∧
      (Q.RamifiedClass f (W.rational _) ∨ Nonempty (W.PositionedDiagram j Q)) := by
  by_cases h : P.locus j = ∅
  · exact .inl ⟨(W.diagram_empty_iff j hp row).mpr h, (W.locus j row).symm.trans h, h,
      GeometricLevi.zero_of_empty j h⟩
  obtain ⟨f⟩ := W.regular_of_match j row (Set.nonempty_iff_ne_empty.mpr h)
  obtain ⟨hG,hH⟩ := D.bounds_of_norms T hn
  have coord : DiagramJordan.Coordinates D := by
    rintro x Q C₀ ⟨h₀, M, r⟩
    exact ht (D := D) Q.ε C₀.α C₀.group C₀.incl Q.torsion C₀.action C₀.fixed h₀ M r
  obtain ⟨Q, h₀ | h₀⟩ := W.compact j diagramJordan diagramWeylLang diagramRemoval diagramExistence
    diagramUnramifiedStatement hp hp.fixedRegularDirection hG hH coord f hc
  · exact False.elim (h h₀.2.2.1)
  refine .inr ⟨f, Q, Set.nonempty_iff_ne_empty.mpr (mt (W.diagram_empty_iff j hp row).mp h),
    h₀.1, h₀.2.imp_right ?_⟩
  rintro ⟨I, ⟨Q'⟩⟩
  obtain ⟨z⟩ := (W.frames hp).exists_base Q' diagramLeviRealization hG
  exact ⟨I, Q', z⟩

end GeometricTarget
end PinnedLevi
end Langlands.Endoscopy.Weighted.Unramified
