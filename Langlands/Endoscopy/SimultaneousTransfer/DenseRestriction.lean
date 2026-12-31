import Langlands.Endoscopy.SimultaneousTransfer.RowSolution
import Langlands.Endoscopy.SimultaneousTransfer.NormDensityProof
import Langlands.Endoscopy.SimultaneousTransfer.NormalizerRegular

/-! # Matching on dense open subsets of the auxiliary Levi -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

open private NormData.dense_on_regular from Langlands.Endoscopy.SimultaneousTransfer.NormDensity

namespace LocalMatching
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {Y V : StableSpace F}
  (A : LocalMatching X Y)

/-- Matching on some dense open set of the regular auxiliary space. -/
def GenericSolution (x : X.tests.Q) (y : Y.tests.Q) : Prop :=
  ∃ s : Set (Regular Y.φ), IsOpen s ∧ Dense s ∧ s ⊆ A.N.rows Y.E ∧
    ∀ j : A.N.rows Y.E, j.val ∈ s → Y.tests.eval j.val y = A.rows.onClass j x

variable {A} {x : X.tests.Q} {y y' : Y.tests.Q}

theorem GenericSolution.unique (h : A.GenericSolution x y) (lc : StableLocalStatement.{u})
    (h' : A.GenericSolution x y') : y = y' := by
  obtain ⟨s, ho, hd, hs, he⟩ := h
  obtain ⟨t, _, hd', _, he'⟩ := h'
  refine Stable.eq_of_dense Y.s lc Y.coherent Y.tori (hd.inter_of_isOpen_left hd' ho) ?_
  intro p hp
  exact (he ⟨p, hs hp.1⟩ hp.1).trans (he' ⟨p, hs hp.1⟩ hp.2).symm

theorem GenericSolution.solves (h : A.GenericSolution x y) (lc : StableLocalStatement.{u})
    (var : A.SliceVariation) : A.rows.Solves x y := by
  obtain ⟨s, _, hd, hs, he⟩ := h
  exact A.solves_of_dense lc var hd hs he

variable (A)

theorem interior_rows_dense : Dense (interior (A.N.rows Y.E)) :=
  NormData.rows_dense Y.E (normDensity _ _ _ _ A.N X.D.reductive X.D.finiteOrder
    Y.E.downstairs Y.E.innerDown)

theorem generic_of_solves (h : A.rows.Solves x y) : A.GenericSolution x y :=
  ⟨_, isOpen_interior, A.interior_rows_dense, interior_subset, fun j _ => h j⟩

/-- Both the auxiliary regularity and the ambient norm condition can be imposed
on open dense subsets before taking their intersection. -/
theorem interior_ambient_dense (W : TargetLevi Y V) :
    Dense (interior (W.W.ambientRows A.N)) := by
  have hreg := W.W.up.dense_pull Y.E.innerUp V.E.upstairs.isConnectedReductive V.E.innerUp
    (TransitionDensity.dense_regular Y.E.upstairs.isConnectedReductive Y.E.innerUp) (by
      rintro g p ⟨m⟩
      have r := m.transport (Y.J.innerIso g⁻¹) (adjointAt_conj _ _ _)
      rw [← TwistedSpace.conj_mul, mul_inv_cancel, ParabolicChart.conj_one] at r
      exact ⟨r⟩)
  have hr := NormData.dense_on_regular (isOpen_interior.preimage W.W.up.chart.continuous_j)
    hreg V.E.upstairs.isConnectedReductive V.E.innerUp
  have : Smooth V.H.X.hom := V.E.downstairs.isConnectedReductive.smooth
  have hd := normDensity _ _ _ _ A.N X.D.reductive X.D.finiteOrder Y.E.downstairs Y.E.innerDown
  have hn := W.W.down.dense_pull Y.E.innerDown V.E.downstairs.isConnectedReductive
    V.E.innerDown hd A.N.strong_conj
  have ho : IsOpen (V.E.project ⁻¹' (W.W.down.chart.j ⁻¹' interior A.N.strongLocus)) :=
    (isOpen_interior.preimage W.W.down.chart.continuous_j).preimage V.E.continuous_project
  have hv := NormData.dense_on_regular ho (hn.preimage V.E.isOpenMap_project)
    V.E.upstairs.isConnectedReductive V.E.innerUp
  have hu : IsOpen ((Subtype.val : Regular V.φ → rationalPoints V.J) ⁻¹'
      (W.W.up.chart.j ⁻¹' interior {p | Nonempty (RegularModel Y.φ p)})) :=
    (isOpen_interior.preimage W.W.up.chart.continuous_j).preimage continuous_subtype_val
  refine Dense.mono (interior_maximal ?_ ((ho.preimage continuous_subtype_val).inter hu))
    (hv.inter_of_isOpen_left hr (ho.preimage continuous_subtype_val))
  rintro p ⟨hp, he⟩
  have he' : W.W.up.chart.j p.val ∈ {q | Nonempty (RegularModel Y.φ q)} :=
    interior_subset he
  refine ⟨he', ?_⟩
  change Y.E.project (W.W.up.chart.j p.val) ∈ A.N.strongLocus
  rw [W.W.project]
  exact interior_subset hp

theorem interior_common_dense (D : LocalMatching M V) (W : TargetLevi Y V) :
    Dense (interior (W.W.commonRows A.N D.N)) := by
  refine Dense.mono (interior_maximal ?_ (isOpen_interior.inter isOpen_interior))
    (D.interior_rows_dense.inter_of_isOpen_left (A.interior_ambient_dense W) isOpen_interior)
  exact fun p hp => ⟨interior_subset hp.1, show p ∈ W.W.ambientRows A.N from interior_subset hp.2⟩

/-- Every relevant restriction is a generic solution, including changes of
identification. No lower regularity of the transfer factors is needed. -/
theorem generic_relevant (laws : RowLaws.{u}) (D : LocalMatching M V)
    (L : SourceLevi X M) (W : TargetLevi Y V) (c : Symmetry V)
    (compat : LeviMatching.Compatible L.L W.W A.A D.A)
    (g : rationalPoints X.G) (k : Equiv.Perm (rationalPoints M.G))
    (act : LeviMatching.PairAction (N := A.N) (D := X.D) L.L W.W D.A c.C c.I g k)
    (h : A.rows.Solves x y) :
    D.GenericSolution (L.constant laws.toDescentLaws x)
      (c.action laws.toDescentLaws (W.restrict laws.toDescentLaws y)) := by
  let U := interior {q | ∃ p, c.I.paired V.E V.E p q}
  have du : Dense U := (laws.paired V.H V.J V.H V.J V.θ V.φ V.θ V.φ V.E V.E c.I).2
  have hd := A.interior_common_dense D W
  refine ⟨_, isOpen_interior.inter isOpen_interior, hd.inter_of_isOpen_right du isOpen_interior,
    fun _ hq => (show _ ∈ W.W.commonRows A.N D.N from interior_subset hq.1).1, ?_⟩
  intro ε hε
  have hc : ε.val ∈ W.W.commonRows A.N D.N := interior_subset hε.1
  have sub : U ⊆ {z | ∃ p, c.I.paired V.E V.E p z} := interior_subset
  obtain ⟨u, hu⟩ := sub hε.2
  obtain ⟨hp, rp, hp'⟩ := act.common _ _ hu hc
  obtain ⟨hq, rq, hq'⟩ := hc
  let p : W.W.up.regular := ⟨u, rp⟩
  let q : W.W.up.regular := ⟨ε.val, rq⟩
  let δ : A.N.rows Y.E := ⟨W.W.up.ambient p, hp'⟩
  let δq : A.N.rows Y.E := ⟨W.W.up.ambient q, hq'⟩
  have wt := act.coeff compat laws.norm laws.rational (p := p) (q := q) hu hp hp' hq hq'
    (A.reps δ) (A.reps δq)
  obtain ⟨w, hw, eq⟩ := compat.sourceRow X.d M.d L.measures A.measures.source laws.norm
    laws.rational laws.full laws.conjugacy orbitalCharacter _ (L.eval laws.toDescentLaws) q hq hq'
    (NormData.consistent (A.reps δq)) (NormData.consistent (D.reps ε))
  rw [wt, Finsupp.support_smul_eq (Units.ne_zero _)] at hw
  rw [wt, map_smul] at eq
  refine h.eval_restrict (n := D.rows) _ _ δ ε (c.C.weight u.val ε.val.val : ℂ) w ?_
    (fun i hi => hw i hi x) eq
  exact (c.eval laws.toDescentLaws u ε.val hu _).trans
    (congrArg (fun z => (c.C.weight u.val ε.val.val : ℂ) * z) (W.eval laws.toDescentLaws p y))

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer
