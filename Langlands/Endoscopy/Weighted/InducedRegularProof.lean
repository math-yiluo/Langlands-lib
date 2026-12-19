import Langlands.Endoscopy.Weighted.InducedRegular
import Langlands.Endoscopy.Weighted.EquisingularComparisonProof
import Langlands.Endoscopy.Weighted.RegularComparisonProof
import Langlands.Endoscopy.Weighted.RootBoundsProof
import Langlands.Endoscopy.Weighted.UnitEvaluationProof

/-! # Regular data from transfer diagrams and unit integrals: proof -/

noncomputable section
open MeasureTheory Langlands.Endoscopy.SimultaneousTransfer
open Langlands.LocalField Langlands.CharZeroLocalField

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t r e l

/-! ## The row in Levi coordinates -/

namespace LeviMatching

variable {A B : Tests.{u,v}} {R : Ordinary A} {M : Subgroup R.G} (L : LeviMatching R M B)

/-- A restricted coefficient is the coefficient of the full Levi matching. -/
theorem rows_coeff_apply (j : L.rows.regular) (i : A.Index) :
    L.rows.coeff j i = L.U.value (L.q j.val) (L.p i) :=
  L.value ⟨j.val, L.sub j.property⟩ i

/-- Restriction to the ambient-regular rows preserves the transfer law. -/
theorem rows_isTransfer : L.rows.IsTransfer L.T :=
  fun f j => L.transfer f ⟨j.val, L.sub j.property⟩

/-- The inclusion carries the Levi centralizer onto the intersection of `M`
with the ambient centralizer. -/
theorem map_centralizer (x : L.X) :
    (L.P.centralizer x).map M.subtype = M ⊓ R.space.centralizer (L.incl x) := by
  ext g
  constructor
  · rintro ⟨m, hm, rfl⟩
    refine ⟨m.property, ?_⟩
    have hm' : L.P.conj m x = x := hm
    change R.space.conj m.val (L.incl x) = L.incl x
    rw [← L.conj, hm']
  · rintro ⟨hgM, hg⟩
    have hg' : R.space.conj g (L.incl x) = L.incl x := hg
    refine ⟨⟨g, hgM⟩, ?_, rfl⟩
    change L.P.conj ⟨g, hgM⟩ x = x
    apply L.injective
    rw [L.conj]
    exact hg'

/-- Relative indices are unchanged by the inclusion of `M`. -/
theorem relIndex_map_neutral (x : L.X) :
    ((L.U.neutral (L.P.ad x)).map M.subtype).relIndex (M ⊓ R.space.centralizer (L.incl x)) =
      (L.U.neutral (L.P.ad x)).relIndex (L.P.centralizer x) := by
  rw [← L.map_centralizer, Subgroup.relIndex_map_map_of_injective _ _ M.subtype_injective]

end LeviMatching

/-- Restriction to the ambient-regular rows, and the row in Levi coordinates. -/
theorem diagramRow : DiagramRowStatement.{u,v,w} := by
  intro A B R M L
  refine ⟨L.rows_isTransfer, ?_⟩
  intro Z _ D locus I _ j S index hP
  obtain ⟨hlocus, hrep⟩ := hP
  have hinj : Function.Injective index := by
    intro r r' h
    apply S.reps.separates r r'
    refine ⟨1, M.one_mem, ?_⟩
    have h1 : R.space.conj 1 (S.δ r) = S.δ r := (R.space.centralizer (S.δ r)).one_mem
    rw [h1, (hrep r).1, (hrep r').1, h]
  have hsupp : ∀ i, L.rows.coeff j i ≠ 0 ↔ ∃ r, index r = i := by
    intro i
    rw [L.rows_coeff_apply, L.U.value_ne_zero_iff]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨r, m, hm, hconj⟩ := S.reps.covers _ (hlocus i k hk)
      refine ⟨r, L.separates _ _ ⟨m, hm, ?_⟩⟩
      rw [← (hrep r).1]
      exact hconj
    · rintro ⟨r, rfl⟩
      obtain ⟨k, hk, -⟩ := (hrep r).2.2
      exact ⟨k, hk⟩
  refine ⟨hinj, ?_, ?_⟩
  · ext i
    simp only [Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_range]
    exact hsupp i
  · intro d hd
    ext i
    rw [leviRow, Finsupp.finsetSum_apply]
    by_cases hi : ∃ r, index r = i
    · obtain ⟨r, rfl⟩ := hi
      rw [Finset.sum_eq_single r (fun r' _ hr' => Finsupp.single_eq_of_ne' (hinj.ne hr'))
        (fun h => absurd (Finset.mem_univ r) h), Finsupp.single_eq_same]
      obtain ⟨hδ, hconn, k, hk, hfac⟩ := (hrep r)
      rw [L.rows_coeff_apply, L.U.formula k _ _ hk, hδ, hconn, L.relIndex_map_neutral, hfac, hd]
      ring
    · have h0 : L.rows.coeff j i = 0 := not_not.mp (mt (hsupp i).mp hi)
      rw [h0, Finset.sum_eq_zero fun r _ => Finsupp.single_eq_of_ne' fun h => hi ⟨r, h⟩]

/-! ## Finite reduction of the auxiliary average -/

namespace Auxiliary

variable {B : Tests.{u,v}} (D : Auxiliary B)

/-- Membership in a central coset in terms of the quotient by the compact open subgroup. -/
theorem mem_cell_iff {x z : D.C} : z ∈ D.cell x ↔ (x : D.C ⧸ D.measure.K) = z :=
  QuotientGroup.eq.symm

theorem isOpen_cell (x : D.C) : IsOpen (D.cell x) :=
  (continuous_const_mul x⁻¹).isOpen_preimage _ D.measure.isOpen

theorem mem_cell_self (x : D.C) : x ∈ D.cell x :=
  D.mem_cell_iff.mpr rfl

/-- A compact set is covered by finitely many pairwise disjoint central cosets:
take a finite subcover by cosets and keep one representative of each coset. -/
theorem exists_disjointCells_cover {s : Set D.C} (hs : IsCompact s) :
    ∃ P : Finset D.C, D.DisjointCells P ∧ ∀ z ∈ s, ∃ x ∈ P, z ∈ D.cell x := by
  classical
  obtain ⟨T, hT⟩ := hs.elim_finite_subcover D.cell D.isOpen_cell
    (fun z _ => Set.mem_iUnion.mpr ⟨z, D.mem_cell_self z⟩)
  let ρ : D.C → D.C := fun x => (x : D.C ⧸ D.measure.K).out
  have hρ : ∀ x, ((ρ x : D.C) : D.C ⧸ D.measure.K) = x := fun x => QuotientGroup.out_eq' _
  refine ⟨T.image ρ, ?_, ?_⟩
  · intro a ha b hb hab
    rw [Finset.coe_image] at ha hb
    obtain ⟨x, -, rfl⟩ := ha
    obtain ⟨y, -, rfl⟩ := hb
    refine Set.disjoint_left.mpr fun z hzx hzy => hab ?_
    rw [D.mem_cell_iff, hρ] at hzx hzy
    change (x : D.C ⧸ D.measure.K).out = (y : D.C ⧸ D.measure.K).out
    rw [hzx, hzy]
  · intro z hz
    obtain ⟨x, hx, hzx⟩ := Set.mem_iUnion₂.mp (hT hz)
    refine ⟨ρ x, Finset.mem_image_of_mem ρ hx, ?_⟩
    rw [D.mem_cell_iff, hρ]
    exact D.mem_cell_iff.mp hzx

end Auxiliary

/-- Given agreement of evaluations on the span of regular integral presentations,
the compactly supported average is a finite sum over disjoint central cosets. -/
theorem regularAverage_of_unitSpan (hspan : UnitSpanStatement.{u,v,e,t,l}) :
    RegularAverageStatement.{u,v,t,e,l} := by
  intro F _ _ _ _ B D j z hz
  obtain ⟨T, f, hcs, hK, hmem, hz⟩ := hz
  let _ := T.topX
  have _ := T.t2
  have _ := T.lc
  have _ := T.sc
  have hr : ∀ c, D.ordinary.r (D.atCenter c (B.eval j)) = f c := fun c =>
    hspan F D.aux D.ordinary T.space _ _ (hmem c)
  obtain ⟨P, hdisj, hcover⟩ := D.exists_disjointCells_cover hcs.isCompact
  have hres : D.Resolves P (B.eval j) := by
    refine ⟨fun x _ y hy => ?_, fun y hy => ?_⟩
    · rw [hr, hr]
      calc f y = f (x * (x⁻¹ * y)) := by rw [mul_inv_cancel_left]
        _ = f x := hK x _ hy
    · rw [hr]
      by_contra hne
      obtain ⟨x, hx, hyx⟩ := hcover y (subset_tsupport f hne)
      exact hy x hx hyx
  refine ⟨P, hdisj, hres, ?_⟩
  rw [← centralSum B D P hdisj _ hres, hz]
  change _ = ∫ c, (↑(D.χ c) : ℂ)⁻¹ * D.ordinary.r (D.atCenter c (B.eval j)) ∂D.measure.μ
  simp only [hr]

/-! ## The comparison for an induced datum -/

namespace InducedRegular

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The intermediate comparisons, from the moving order bounds, the diagram row,
the regular integral presentations and the finite central reduction. -/
theorem comparison [CharZero F] (P : InducedRegular.{u,v,w,t,e,l} F)
    (hspan : UnitSpanStatement.{u,v,e,t,l}) (hmove : MovingOrderStatement.{t}) :
    P.Comparison := by
  obtain ⟨hpos, hunit, -⟩ := hmove F P.rank P.dim P.bound P.n P.size P.θ P.finiteOrder
  obtain ⟨htr, hrow⟩ := diagramRow.{u,v,w} P.A P.B P.R P.M P.L
  let _ := P.top.topX
  have _ := P.top.t2
  have _ := P.top.lc
  have _ := P.top.sc
  refine ⟨hpos, hunit, htr, fun j => ?_, fun j r => ?_, fun j n => ?_⟩
  · exact (hrow P.Z P.D (P.locus j) (P.Rep j) j (P.sums j) (P.index j) (P.diagrams j)).2.2 _
      P.scale
  · exact hspan F P.A P.R P.top.space _ _ (Submodule.subset_span ⟨_, _, P.integrals j r⟩)
  · exact regularAverage_of_unitSpan hspan F P.B (P.aux n) j.val (P.raw j n) (P.averages j n)

end InducedRegular

/-- The comparison for a family of induced data, with both regular evaluations. -/
theorem inducedComparison_of (hspan : UnitSpanStatement.{u,v,e,t,l})
    (hmove : MovingOrderStatement.{t}) (hbridge : RegularBridgeStatement.{u,v,w,t,r}) :
    InducedComparisonStatement.{u,v,w,t,r,e,l} := by
  intro F _ _ _ _ _ ι p
  have hcomp : ∀ i, (p i).Comparison := fun i => (p i).comparison hspan hmove
  exact ⟨hcomp, fun i j => (hbridge F ι fun i => (p i).toRegular (hcomp i)).1 i j, Iff.rfl⟩

/-- The three assertions, given the evaluation of regular unit integrals. -/
theorem inducedRegular_of_unitEvaluation (hunit : UnitEvaluationStatement.{u,v,e,t,l}) :
    InducedRegularStatement.{u,v,w,t,r,e,l} :=
  ⟨diagramRow, regularAverage_of_unitSpan hunit.2.2,
    inducedComparison_of hunit.2.2 movingOrder regularBridge⟩

/-- The row in Levi coordinates, the finite central sums and the comparison
for induced regular data. -/
theorem inducedRegular : InducedRegularStatement.{u,v,w,t,r,e,l} :=
  inducedRegular_of_unitEvaluation unitEvaluation

end Langlands.Endoscopy.Weighted.Unramified
