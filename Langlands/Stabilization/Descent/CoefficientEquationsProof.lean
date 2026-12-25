import Langlands.Stabilization.Descent.CoefficientEquations
import Langlands.GroupScheme.Derived.CommutativeTriviality

/-! # Uniqueness and the maximal and torus terms in geometric recursion

Proof of `System.CoefficientEquationsStatement` (Mœglin–Waldspurger, vol. 2,
VI.5.2 and VI.5.4). -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global GroupScheme Endoscopy.Weighted.OrbitalGerm

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- A stable functional takes the same value on the images of a stable test class
under two linear sections. -/
theorem Input.IsStable.eval_lift {B : Input F V} {d : Dist B.ordinary}
    (hd : B.IsStable d) (s t : B.Lift) (x : B.stable.Q) :
    d (s.val x) = d (t.val x) := by
  have hs : B.stable.classOf (s.val x) = x := LinearMap.congr_fun s.property x
  have ht : B.stable.classOf (t.val x) = x := LinearMap.congr_fun t.property x
  have h : s.val x - t.val x ∈ B.stable.kernel :=
    Submodule.Quotient.eq _ |>.mp (hs.trans ht.symm)
  exact sub_eq_zero.mp ((map_sub d _ _).symm.trans (LinearMap.mem_ker.mp (hd h)))

/-- A summand of the endoscopic expansion of stable lower coefficients does not depend
on the section. -/
theorem Term.contribution_eq {A B : Input F V} {D : A.X.Datum}
    (e : Term A B D) (d : B.Class → Dist B.ordinary) (hd : ∀ P, B.IsStable (d P))
    (s t : B.Lift) (O : A.Class) :
    e.contribution s d O = e.contribution t d O := by
  have h : B.IsStable (e.unionSum d O) := by
    change ∀ ⦃x : B.ordinary.Q⦄, x ∈ B.stable.kernel → e.unionSum d O x = 0
    intro x hx
    unfold unionSum
    simp only [LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun P _ => LinearMap.mem_ker.mp (hd P.val hx)
  have he : s.val.dualMap (e.unionSum d O) = t.val.dualMap (e.unionSum d O) := by
    apply LinearMap.ext
    exact fun x => h.eval_lift s t x
  unfold contribution
  rw [he]

/-- The simply connected cover of the derived group of a torus has Lie dimension zero. -/
theorem Triplet.dimSC_torus (X : Triplet F) (h : IsTorus X.group.G) : X.dimSC = 0 := by
  let := h.isCommMonObj
  let := X.group.reductive.isAffineHom
  let := X.group.cover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  have hd : Limits.IsZero X.group.der :=
    (Grp.isZero_trivial _).of_iso X.group.derived.commSourceIsoTrivial
  have hc : Limits.IsZero X.group.sc := by
    apply (Limits.IsZero.iff_id_eq_zero _).mpr
    exact X.group.cover.hom_ext X.group.cover.isSimplyConnected.isSemisimple
      X.group.cover.isCentralIsogeny (hd.eq_of_tgt _ _) (hd.eq_of_tgt _ _)
  let e := (Grp.forget _).mapIso (hc.iso (Grp.isZero_trivial _))
  have ht : Limits.IsTerminal X.group.sc.X :=
    CartesianMonoidalCategory.isTerminalTensorUnit.ofIso e.symm
  have : Subsingleton (GroupScheme.Lie.AffinePoints X.group.sc (DualNumber F)) :=
    ⟨ht.hom_ext⟩
  unfold dimSC GroupScheme.Lie.dimension
  exact Module.finrank_eq_zero_of_subsingleton _ _

namespace System

variable (S : System.{u} F V)

/-- The recursively defined coefficients satisfy the recursion. -/
theorem stableWith_satisfies (s : S.Lifts) : S.Satisfies s (S.stableWith s) := by
  intro i
  unfold stableWith
  rw [WellFounded.fix_eq]

/-- The recursion has exactly one solution for each family of sections. -/
theorem satisfies_iff (s : S.Lifts) (d : ∀ i : S.Inner, S.Values i.val) :
    S.Satisfies s d ↔ d = S.stableWith s := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ S.stableWith_satisfies s⟩
  funext i
  induction i using (measure S.rank).wf.induction with
  | h i ih =>
    rw [h i, S.stableWith_satisfies s i]
    exact congrArg (fun z => (S.input i.val).invariant - S.transferred s i.val z)
      (funext fun j => ih (S.child i.val j) (((S.family i.val).term j).smaller i.property))

/-- Stability of the lower `SA` makes the transfer sum independent of the sections. -/
theorem transferred_eq (i : S.I) (h : S.StableBelow i) (s t : S.Lifts) :
    S.transferred s i (fun j => S.SA (S.child i j)) =
      S.transferred t i (fun j => S.SA (S.child i j)) := by
  funext O
  exact Finset.sum_congr rfl fun j _ =>
    ((S.family i).term j).contribution_eq _ (h j) _ _ O

/-- With lower stability at every inner entry, every family of sections gives `SA`. -/
theorem stableWith_eq (h : ∀ i : S.Inner, S.StableBelow i.val) (s : S.Lifts) :
    S.stableWith s = S.SA := by
  apply Eq.symm
  apply (S.satisfies_iff s S.SA).mp
  intro i
  rw [S.transferred_eq i.val (h i) s (fun k => (S.input k).lift)]
  exact S.stableWith_satisfies _ i

/-- The maximal term identity of MW VI.5.4 for a quasi-split inner entry. -/
theorem AE_inner (i : S.Inner) : S.AE i.val = (S.input i.val).invariant := by
  unfold AE
  rw [dite_eq_left i.property]
  change _ + S.SA i = _
  have h : S.SA i = (S.input i.val).invariant -
      S.transferred (fun k => (S.input k).lift) i.val (fun j => S.SA (S.child i.val j)) :=
    S.stableWith_satisfies _ i
  rw [h, add_sub_cancel]

/-- For a torus the rank is zero and the stable coefficient is the invariant one. -/
theorem SA_torus (i : S.Inner) (h : IsTorus (S.input i.val).X.group.G) :
    S.rank i = 0 ∧ S.SA i = (S.input i.val).invariant := by
  have hz : S.rank i = 0 := (S.input i.val).X.dimSC_torus h
  have : IsEmpty (S.family i.val).J := ⟨fun j => by
    have hlt : S.rank (S.child i.val j) < S.rank i :=
      ((S.family i.val).term j).smaller i.property
    rw [hz] at hlt
    exact Nat.not_lt_zero _ hlt⟩
  refine ⟨hz, ?_⟩
  unfold SA
  rw [S.stableWith_satisfies]
  funext O
  simp [transferred]

/-- MW VI.5.2 and VI.5.4 in the fixed orbital coordinates. -/
theorem coefficientEquations : CoefficientEquationsStatement.{u} := by
  intro F _ _ V S
  exact ⟨S.satisfies_iff, S.transferred_eq, S.stableWith_eq, S.AE_inner, S.SA_torus⟩

end System

end Langlands.Stabilization.Descent.GeometricCoefficients
