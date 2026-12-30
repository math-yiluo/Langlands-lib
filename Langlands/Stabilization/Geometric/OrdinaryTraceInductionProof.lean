import Langlands.Stabilization.Geometric.OrdinaryTraceInduction
import Langlands.Stabilization.Geometric.OrdinaryLeviExpansionProof
import Langlands.Stabilization.Geometric.OrdinaryLevelsProof
import Langlands.Stabilization.Geometric.OrdinaryTraceProof

/-! # Well-founded construction for the trace equations and Levi expansions -/

noncomputable section

open Langlands.Global
open scoped Classical

namespace Langlands.Stabilization.Geometric

namespace OrdinaryFamily.Solution.Levels.TraceData

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : OrdinaryFamily F} {U : A.Solution} {D : U.Levels} {P : Set ↥A.settings}
    {R : D.TraceData P} {i : ↥P}

private theorem stability {B : U.AuxiliaryTraces i.val} {T : GeometricTrace (U.problem i.val)}
    (ht : D.TraceExpansions i.val (R.X i) B (R.I i) T)
    (h : i.val.val.G.toMultipleGroup.IsQuasiSplit) (hl : (R.X i).StableLocal) :
    i.val.val.D.stablyNull ≤ LinearMap.ker (T.residual h) ↔
      (U.problem i.val).C.ResidualStable .orbital h := by
  have heq (f) (hf : f ∈ i.val.val.D.stablyNull) :
      T.residual h f = (U.problem i.val).C.residualForm .orbital h f :=
    sub_eq_zero.mp ((ht.2.2 h hl).2 f hf)
  constructor
  · intro hs f _ hf
    rw [← heq f hf]
    exact hs hf
  · intro hs f hf
    change T.residual h f = 0
    exact (heq f hf).trans (hs f Submodule.mem_top hf)

private theorem step (h : R.Inputs) (i : ↥P) (B : U.AuxiliaryTraces i.val)
    (hb : ∀ e, ∃ b, D.TraceExpansions (R.next i e).val (R.X (R.next i e)) b
      (R.I (R.next i e)) (B e)) : B.Stable ∧ D.TraceInputs i.val (R.X i) B (R.I i) := by
  constructor
  · intro e
    obtain ⟨b, he⟩ := hb e
    exact (stability (R := R) (i := R.next i e) he ((A.transfers i.val).aux e).quasiSplit
      (h.localBelow i e)).mpr (h.orbital i e)
  refine ⟨h.inner i, h.orbital i, ?_⟩
  intro f
  obtain ⟨M⟩ := h.rows i f
  refine ⟨h.invariant i f, h.support i f, ⟨⟨M.g, M.matched, fun e => R.X (R.next i e), ?_,
    M.E, M.prime, M.primeRatio, M.support, M.pairs, M.C, M.formula, M.split, M.missing,
    M.classes, M.labels, M.ratio, M.rows, M.stable⟩⟩⟩
  intro e
  obtain ⟨b, he⟩ := hb e
  exact (he.2.1 (M.g e)).2.2 ((A.transfers i.val).aux e).quasiSplit

private theorem existence (H : A.Inputs) (h : R.Inputs) : ∃ T, R.Solves T ∧ R.Expansions T := by
  let r := measure fun i : ↥P => i.val.val.G.inductionRank
  have lt (i : ↥P) (e : (A.transfers i.val).reps.Index) : r.rel (R.next i e) i :=
    ((ordinaryLevels A H).2.2 U).1.2.2.1 i.val e
  -- The step uses only the existence of lower witnesses to the expansions.
  let Z (i : ↥P) := {T : GeometricTrace (U.problem i.val) //
    ∃ B, D.TraceExpansions i.val (R.X i) B (R.I i) T}
  let lower (i : ↥P) (a : ∀ j, r.rel j i → Z j) : U.AuxiliaryTraces i.val :=
    fun e => (a _ (lt i e)).val
  have build (i : ↥P) (a : ∀ j, r.rel j i → Z j) :
      ∃ z : Z i, (lower i a).Step (R.I i) z.val ∧
        D.TraceExpansions i.val (R.X i) (lower i a) (R.I i) z.val := by
    obtain ⟨hs, hi⟩ := step h i (lower i a) fun e => (a _ (lt i e)).property
    obtain ⟨T, ⟨ht, he⟩, _⟩ := ordinaryLeviExpansion H D i.val (R.X i) (lower i a) (R.I i) hs hi
    exact ⟨⟨T, lower i a, he⟩, ht, he⟩
  let make (i : ↥P) (a : ∀ j, r.rel j i → Z j) : Z i := (build i a).choose
  let z : ∀ i, Z i := r.wf.fix make
  let T : Traces U P := fun i => (z i).val
  -- The fixed point equation recovers the expansions for the actual restrictions of T.
  have fixed (i) : (R.below T i).Step (R.I i) (T i) ∧
      D.TraceExpansions i.val (R.X i) (R.below T i) (R.I i) (T i) := by
    change (R.below T i).Step (R.I i) (z i).val ∧
      D.TraceExpansions i.val (R.X i) (R.below T i) (R.I i) (z i).val
    have hz : z i = make i (fun j _ => z j) := r.wf.fix_eq make i
    rw [hz]
    exact (build i (fun j _ => z j)).choose_spec
  refine ⟨T, fun i => (fixed i).1, ?_⟩
  intro i
  obtain ⟨hs, hi⟩ := step h i (R.below T i) fun e => (z (R.next i e)).property
  exact ⟨hs, hi, (fixed i).2, stability (R := R) (i := i) (fixed i).2⟩

private theorem unique (H : A.Inputs) {T T' : Traces U P}
    (ht : R.Solves T) (he : R.Expansions T) (ht' : R.Solves T') : T' = T := by
  funext j
  apply (measure fun i : ↥P => i.val.val.G.inductionRank).wf.induction j
  intro i ih
  have hb : R.below T' i = R.below T i := by
    funext e
    exact ih (R.next i e) (((ordinaryLevels A H).2.2 U).1.2.2.1 i.val e)
  have hi := ht' i
  rw [hb] at hi
  exact ((ordinaryTrace H U i.val (R.I i) (R.below T i)).1.mp (he i).1).unique hi (ht i)

end OrdinaryFamily.Solution.Levels.TraceData

open OrdinaryFamily.Solution.Levels.TraceData in
/-- The trace equations have a unique solution on the closed family, and every
solution satisfies the Levi expansions and the local stability criterion. -/
theorem ordinaryTraceInduction : OrdinaryTraceInductionStatement := by
  intro F _ _ _ A H U D P R h
  obtain ⟨T, ht, he⟩ := existence H h
  refine ⟨⟨T, ht, fun _ ht' => unique H ht he ht'⟩, fun T' ht' => ?_⟩
  rwa [unique H ht he ht']

end Langlands.Stabilization.Geometric
