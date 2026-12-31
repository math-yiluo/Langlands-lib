import Langlands.Endoscopy.SimultaneousTransfer.MatchedClosed
import Langlands.Endoscopy.SimultaneousTransfer.RowRestrictionProof
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! # Constant-term comparison for individual matching solutions -/
noncomputable section
universe u v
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

namespace Matching
variable {A B C E : Tests.{u,v}} (m : Matching A B)

/-- The right side of the matching equation on the source orbital quotient. -/
def onClass (j : m.regular) : A.Q →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ A.eval (m.coeff j)

theorem onClass_apply (j : m.regular) (f : A.Test) : m.onClass j (A.classOf f) = m.row j f := by
  rw [onClass, row, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum, Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply]
  rfl

/-- A solution of all the equations for one source class. -/
def Solves (x : A.Q) (y : B.Q) : Prop := ∀ j : m.regular, B.eval j.val y = m.onClass j x

theorem solves_iff (f : A.Test) (g : B.Test) : m.Solves (A.classOf f) (B.classOf g) ↔
    ∀ j : m.regular, B.orbital j.val g = m.row j f := by
  simp only [Solves, onClass_apply]
  rfl

variable {m} {x : A.Q} {y : B.Q} {n : Matching C E}

theorem Solves.unique (h : m.Solves x y) (hd : m.Determines) {y' : B.Q}
    (h' : m.Solves x y') : y = y' := hd.eq_of_eval_eq fun j => (h j).trans (h' j).symm

theorem Solves.eval_restrict (h : m.Solves x y) (z : C.Q) (t : E.Q)
    (j : m.regular) (k : n.regular) (b : ℂ) (w : A.Index → C.Index →₀ ℂ)
    (hr : E.eval k.val t = b * B.eval j.val y)
    (hw : ∀ i ∈ (m.coeff j).support, A.eval i x = Finsupp.linearCombination ℂ C.eval (w i) z)
    (hn : n.coeff k = b • Finsupp.linearCombination ℂ w (m.coeff j)) :
    E.eval k.val t = n.onClass k z := by
  rw [hr, h, onClass, onClass, hn, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Finsupp.linearCombination_linearCombination]
  congr 1
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum,
    Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, hw i hi]

theorem Solves.compare (h : m.Solves x y) {c : A.Q →ₗ[ℂ] C.Q} {r : B.Q →ₗ[ℂ] E.Q}
    (hc : m.Restricts n c r) {t : E.Q} (ht : n.Solves (c x) t) : r y = t := by
  obtain ⟨s, hsep, hrow⟩ := hc
  apply hsep
  intro k hk
  obtain ⟨j, b, w, hr, hw, hn⟩ := hrow k hk
  rw [ht k]
  exact h.eval_restrict _ _ j k b w (hr y) (fun i hi => hw i hi x) hn

theorem Solves.vanish (h : m.Solves x y) {r : B.Q →ₗ[ℂ] E.Q}
    (hc : m.EmptyRestriction r) : r y = 0 := by
  obtain ⟨s, hsep, hrow⟩ := hc
  apply hsep
  intro k hk
  obtain ⟨j, b, hr, hm⟩ := hrow k hk
  rw [hr, h, onClass, hm, map_zero, LinearMap.zero_apply, mul_zero]

end Matching

namespace LocalMatching
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F} {Y V : StableSpace F}
  (A : LocalMatching X Y)

theorem solves_of_dense (lc : StableLocalStatement.{u}) (var : A.SliceVariation)
    {s : Set (Regular Y.φ)} (hd : Dense s) (hs : s ⊆ A.N.rows Y.E) {x : X.tests.Q} {y : Y.tests.Q}
    (he : ∀ j : A.N.rows Y.E, j.val ∈ s → Y.tests.eval j.val y = A.rows.onClass j x) :
    A.rows.Solves x y := by
  obtain ⟨f, rfl⟩ := X.tests.kernel.mkQ_surjective x
  obtain ⟨g, rfl⟩ := Y.tests.kernel.mkQ_surjective y
  apply (A.rows.solves_iff f g).mpr
  have hi : IsInducing (Subtype.val : A.N.rows Y.E → Regular Y.φ) := ⟨rfl⟩
  have hd' : Dense ((Subtype.val : A.N.rows Y.E → Regular Y.φ) ⁻¹' s) := by
    apply hi.dense_iff.mpr
    intro j
    refine closure_mono ?_ (hd j.val)
    intro p hp
    exact ⟨⟨p, hs hp⟩, hp, rfl⟩
  have hl := (lc Y.H Y.J Y.θ Y.φ Y.E Y.S Y.coherent Y.tori Y.s g).continuous
  have h : (fun j : A.N.rows Y.E => Y.tests.orbital j.val g) =
      (fun j : A.N.rows Y.E => A.rows.row j f) := by
    refine Continuous.ext_on hd' (hl.comp continuous_subtype_val)
      (A.locallyConstant_rows var f).continuous ?_
    intro j hj
    exact (he j hj).trans (A.rows.onClass_apply j f)
  exact congrFun h

/-- For a single ambient solution, every relevant restriction, in any
compatible identification, solves the matching equations at the constant term. -/
theorem solves_relevant (laws : RowLaws.{u}) (D : LocalMatching M V)
    (L : SourceLevi X M) (W : TargetLevi Y V) (c : Symmetry V)
    (compat : LeviMatching.Compatible L.L W.W A.A D.A)
    (g : rationalPoints X.G) (k : Equiv.Perm (rationalPoints M.G))
    (act : LeviMatching.PairAction (N := A.N) (D := X.D) L.L W.W D.A c.C c.I g k)
    (var : D.SliceVariation) {x : X.tests.Q} {y : Y.tests.Q} (h : A.rows.Solves x y) :
    D.rows.Solves (L.constant laws.toDescentLaws x)
      (c.action laws.toDescentLaws (W.restrict laws.toDescentLaws y)) := by
  let U := interior {q | ∃ p, c.I.paired V.E V.E p q}
  have du : Dense U := (laws.paired V.H V.J V.H V.J V.θ V.φ V.θ V.φ V.E V.E c.I).2
  have hd := laws.common X.G M.G Y.H V.H Y.J V.J X.α M.α Y.θ Y.φ V.θ V.φ Y.E V.E
    W.W A.N D.N X.D.reductive M.D.reductive X.D.finiteOrder M.D.finiteOrder
  refine D.solves_of_dense laws.locallyConstant var (hd.inter_of_isOpen_right du isOpen_interior)
    (fun _ hq => hq.1.1) ?_
  intro ε hε
  have sub : U ⊆ {z | ∃ p, c.I.paired V.E V.E p z} := interior_subset
  obtain ⟨u, hu⟩ := sub hε.2
  obtain ⟨hp, rp, hp'⟩ := act.common _ _ hu hε.1
  obtain ⟨hq, rq, hq'⟩ := hε.1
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
