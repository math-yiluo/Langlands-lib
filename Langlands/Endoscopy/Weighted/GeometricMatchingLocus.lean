import Langlands.Endoscopy.Weighted.DiagramMatchingRow
import Langlands.Endoscopy.Weighted.RegularDiagramFibre
import Langlands.Endoscopy.Weighted.DiagramCompactnessProof
import Langlands.Endoscopy.Weighted.DiagramGeometricClassProof
import Langlands.Endoscopy.Weighted.RegularExclusion
import Langlands.Endoscopy.Weighted.UnitEvaluationProof

/-! # The geometric matching locus on a rational Levi row -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.Unramified

open GroupScheme CentralProjection
attribute [local instance] diagramTopology

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}

namespace GeometricLevi

variable (C : GeometricLevi (D := D) (Z := Z) (B := B) P R O) (j : P.L.rows.regular)

/-- The full image of the rational Levi points satisfying the geometric
torus equation, with no choice of frame or class representatives. -/
def matchingLocus : Set P.R.X :=
  P.L.incl '' {x | O.GeometricPair (C.target (P.L.q j.val)) (C.coordinates.geometric x)}

theorem mem_matchingLocus (x : P.L.X) :
    P.L.incl x ∈ C.matchingLocus j ↔
      O.GeometricPair (C.target (P.L.q j.val)) (C.coordinates.geometric x) := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact P.L.injective h ▸ hy
  · exact fun hx => ⟨x, hx, rfl⟩

theorem conjugate {δ : P.R.X} (hδ : δ ∈ C.matchingLocus j) {a : P.R.G} (ha : a ∈ P.M) :
    P.R.space.conj a δ ∈ C.matchingLocus j := by
  obtain ⟨x, ⟨t, g, h, hx, ht⟩, rfl⟩ := hδ
  let u : P.M := ⟨a, ha⟩
  refine ⟨P.L.P.conj u x, ⟨t, g * C.coordinates.f u, h, ?_, ht⟩, P.L.conj u x⟩
  rw [B.conj_mul, ← hx, TwistedSpace.conj, C.coordinates.right, C.coordinates.left, map_inv]
  rfl

/-- Only the forward implication of the diagram test is used here. -/
theorem locus_subset : P.locus j ⊆ C.matchingLocus j := by
  intro δ hδ
  obtain ⟨k, a, ha, rfl⟩ := (P.sums j).reps.covers δ hδ
  obtain ⟨he, -, l, hl, -⟩ := (P.diagrams j).2 k
  rw [he]
  exact C.conjugate j ((C.mem_matchingLocus j _).mpr (C.pair l _ _ hl)) ha

section Noncompact
variable [IsTopologicalGroup H] [T2Space H]

/-- Noncompactness excludes even points satisfying the geometric equation
that have not been indexed by the row. -/
theorem misses_of_noncompact (hn : ¬ IsCompactElement (C.target (P.L.q j.val))) :
    ∀ δ ∈ C.matchingLocus j, ∀ g, P.R.space.conj g δ ∉ P.R.coset := by
  rintro _ ⟨x, hx, rfl⟩ g hg
  obtain ⟨n, hn', hu⟩ := C.coordinates.common
  obtain ⟨r, hr, hr'⟩ := hu x
  exact hn (((diagramCompactness O _ _ hx).2.2 (J := H)).1
    (R.i.comp P.M.subtype) C.coordinates.f (LeviCoordinates.closed (P := P) R)
    C.coordinates.continuous _ n hn' r hr hr' (R.of_mem P.top hg))

theorem zero_of_noncompact (hn : ¬ IsCompactElement (C.target (P.L.q j.val))) :
    (∀ k, (P.sums j).integral k = 0) ∧ (P.sums j).transferred = 0 := by
  have h (k : P.Rep j) : (P.sums j).integral k = 0 := by
    have hm := C.misses_of_noncompact j hn _ (C.locus_subset j ((P.sums j).reps.mem k))
    rw [← (P.comparison unitSpan movingOrder).integral j k]
    exact LinearMap.mem_ker.mp (offUnitSpan_le_ker.{a,b,0,e,0} F P.R P.top
      (Submodule.subset_span ⟨_, _, _, P.integrals j k, hm⟩))
  refine ⟨h, Finset.sum_eq_zero fun k _ => ?_⟩
  rw [h, mul_zero, zero_div]

end Noncompact

omit [CharZero F] in
theorem zero_of_empty (he : P.locus j = ∅) :
    IsEmpty (P.Rep j) ∧ P.L.rows.coeff j = 0 ∧ (P.sums j).transferred = 0 := by
  have hempty : IsEmpty (P.Rep j) := ⟨fun k =>
    Set.eq_empty_iff_forall_notMem.mp he _ ((P.sums j).reps.mem k)⟩
  refine ⟨hempty, ?_, Finset.sum_eq_zero fun k _ => isEmptyElim k⟩
  ext i
  rw [Finsupp.zero_apply, P.L.rows_coeff_apply]
  by_contra hn
  obtain ⟨l, hl⟩ := (P.L.U.value_ne_zero_iff _ _).mp hn
  exact Set.eq_empty_iff_forall_notMem.mp he _ ((P.diagrams j).1 i l hl)

/-- Absence of a diagram at the torsion part forces emptiness already
for the geometric test on rational points. -/
theorem empty_of_no_diagram (he : DiagramExistenceStatement.{v})
    (hp : D.HasPinning) (hd : HasFixedRegularDirection D.t D.α)
    (T : RegularDiagramFibre O (C.target (P.L.q j.val)))
    (Q : DiagramJordan D (C.target (P.L.q j.val))) (hε : O.diagramLocus Q.ε = ∅) :
    C.matchingLocus j = ∅ ∧ P.locus j = ∅ ∧ IsEmpty (P.Rep j) ∧
      P.L.rows.coeff j = 0 ∧ (P.sums j).transferred = 0 := by
  have h := (he hp hd O _ (C.target_rational (P.L.q j.val)) T.endoscopic).2
    _ _ Q.product Q.commute Q.compact Q.rational Q.top Q.torsion hε
  have h₁ : C.matchingLocus j = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    rintro _ ⟨x, hx, rfl⟩
    exact (Set.eq_empty_iff_forall_notMem.mp h) _
      ⟨C.source_rational x, T.twisted diagramGeometricClass hx, hx⟩
  have h₂ : P.locus j = ∅ := Set.eq_empty_of_subset_empty (h₁ ▸ C.locus_subset j)
  exact ⟨h₁, h₂, zero_of_empty j h₂⟩

end GeometricLevi

namespace DiagramLevi

variable (C : DiagramLevi (D := D) (Z := Z) (B := B) P R O) (M : DiagramLeviModel C)
  (j : P.L.rows.regular)

/-- For a row presented by frames, removal alone suffices. No converse
to the diagram test or regularity test in the reference tori is needed. -/
theorem empty_of_no_diagram (hr : DiagramRemovalStatement.{0,v})
    (Q : DiagramJordan D (C.target (P.L.q j.val))) (hε : O.diagramLocus Q.ε = ∅) :
    P.locus j = ∅ ∧ IsEmpty (P.Rep j) ∧ P.L.rows.coeff j = 0 ∧
      (P.sums j).transferred = 0 := by
  have h₀ := ((hr O _).2 _ _ Q.product Q.commute Q.compact Q.centralizer
    Q.rational Q.top Q.torsion).2 hε
  have h : P.locus j = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro δ hδ
    obtain ⟨k, -⟩ := (P.sums j).reps.covers _ hδ
    obtain ⟨-, -, l, hl, -⟩ := (P.diagrams j).2 k
    exact Set.eq_empty_iff_forall_notMem.mp h₀ _ (C.frame l _ _ hl)
  exact ⟨h, GeometricLevi.zero_of_empty j h⟩

/-- On a regular fibre the row model amounts to equality of the two
loci, the geometric meaning of the diagram test, and the rational
description of the neutral subgroups. -/
theorem rowModel_iff (hr : DiagramRemovalStatement.{0,v}) (he : DiagramExistenceStatement.{v})
    (hp : D.HasPinning) (hd : HasFixedRegularDirection D.t D.α)
    (T : RegularDiagramFibre O (C.target (P.L.q j.val))) :
    DiagramRowModel C M j ↔
      P.locus j = (C.geometric hr).matchingLocus j ∧
      (∀ x, O.GeometricPair (C.target (P.L.q j.val)) (C.coordinates.geometric x) ↔
        ∃ k, P.L.U.diagram k (P.L.q j.val) x) ∧
      ∀ x, O.GeometricPair (C.target (P.L.q j.val)) (C.coordinates.geometric x) →
        ∃ W, IsGeometricTorusPart B (C.coordinates.geometric x) W ∧
          P.L.U.neutral (P.L.P.ad x) = (W.comap (twistRationalMap F D.G)).map M.f.toMonoidHom := by
  constructor
  · intro hm
    have test (x) : O.GeometricPair (C.target (P.L.q j.val)) (C.coordinates.geometric x) ↔
        ∃ k, P.L.U.diagram k (P.L.q j.val) x := by
      constructor
      · intro hx
        obtain ⟨S, hS⟩ := T.joins he diagramGeometricClass hp hd
          (C.target_rational _) (C.source_rational x) hx
        exact hm.converse x S hS
      · rintro ⟨k, hk⟩
        exact (C.geometric hr).pair k x _ hk
    refine ⟨Set.Subset.antisymm ((C.geometric hr).locus_subset j) ?_, test, ?_⟩
    · rintro _ ⟨x, hx, rfl⟩
      obtain ⟨k, hk⟩ := (test x).mp hx
      obtain ⟨i, a, rfl⟩ := hm.indexed x k hk
      have hconj : O.GeometricPair (C.target (P.L.q j.val))
          (C.coordinates.geometric (P.L.p i)) := by
        apply ((C.geometric hr).mem_matchingLocus j _).mp
        have hy := (C.geometric hr).conjugate j
          (((C.geometric hr).mem_matchingLocus j _).mpr hx) (P.M.inv_mem a.property)
        rw [P.L.conj, ← P.R.space.conj_mul, mul_inv_cancel] at hy
        rwa [show P.R.space.conj 1 (P.L.incl (P.L.p i)) = P.L.incl (P.L.p i) from
          (P.R.space.centralizer _).one_mem] at hy
      obtain ⟨k', hk'⟩ := (test _).mp hconj
      rw [P.L.conj]
      exact hm.closed _ ((P.diagrams j).1 i k' hk') _ a.property
    · intro x hx
      obtain ⟨k, hk⟩ := (test x).mp hx
      exact hm.neutral x k hk
  · rintro ⟨hl, ht, hn⟩
    refine ⟨fun x S hS => (ht x).mp ((hr O _).1 S _ hS), ?_, ?_, ?_⟩
    · intro x k hk
      have hx : P.L.incl x ∈ P.locus j := by
        rw [hl, (C.geometric hr).mem_matchingLocus]
        exact (ht x).mpr ⟨k, hk⟩
      obtain ⟨r, a, ha, heq⟩ := (P.sums j).reps.covers _ hx
      refine ⟨P.index j r, ⟨a, ha⟩, P.L.injective ?_⟩
      rw [P.L.conj, ← ((P.diagrams j).2 r).1]
      exact heq
    · rw [hl]
      exact fun _ hx _ ha => (C.geometric hr).conjugate j hx ha
    · exact fun x k hk => hn x ((ht x).mpr ⟨k, hk⟩)

end DiagramLevi

end Langlands.Endoscopy.Weighted.Unramified
