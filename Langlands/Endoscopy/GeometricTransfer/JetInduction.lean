import Langlands.Endoscopy.GeometricTransfer.JetRestriction

/-! # Induction of measured local distributions and the three families of relations -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.SimultaneousTransfer.Diagram
open GeometricTransfer
universe u v w a b c
variable {D : Diagram.{u,v,w}} {W : ∀ i, JetModel.{_,a,b} (D.stable i).Q}
  {U : ∀ e r, JetModel.{_,a,b} (D.auxiliary e r).Q}
  (B : ∀ i, JetModel.Distributions.{_,a,b,c} (W i))
  (C : ∀ e r, JetModel.Distributions.{_,a,b,c} (U e r))

variable [Fintype D.E]
namespace JetRestrictions
variable (R : D.JetRestrictions W U)

/-- Induction in a specified occurrence, including a top occurrence. -/
def induce {i : D.Plus} (p : D.Occurrence i) :
    (B i).Space →ₗ[ℂ] (∀ e, (B (D.top e)).Space) :=
  (D.ellipticDist B).transpose (B i) (R.occurrence p)

def induceAux (e : D.E) (r : D.Irrelevant e) :
    (C e r).Space →ₗ[ℂ] (∀ f, (B (D.top f)).Space) :=
  (D.ellipticDist B).transpose (C e r) ((R.aux e r).comp (ContinuousLinearMap.proj e))

theorem eval_induce {i : D.Plus} (p : D.Occurrence i) (d : (B i).Space) :
    (D.ellipticDist B).eval (R.induce B p d) = (D.atPair p).dualMap ((B i).eval d) :=
  (D.ellipticDist B).eval_transpose (B i) _ _ (R.occurrence_loc p) d

theorem eval_induceAux (e : D.E) (r : D.Irrelevant e) (d : (C e r).Space) :
    (D.ellipticDist B).eval (R.induceAux B C e r d) =
      (D.atIrrelevant e r).dualMap ((C e r).eval d) :=
  (D.ellipticDist B).eval_transpose (C e r) _ _ (fun y => R.aux_loc e r (y e)) d

theorem eval_induce_sub {i : D.Plus} (p q : D.Occurrence i) (d : (B i).Space) :
    (D.ellipticDist B).eval ((R.induce B p - R.induce B q) d) =
      (D.atPair p - D.atPair q).dualMap ((B i).eval d) := by
  rw [LinearMap.sub_apply, map_sub, R.eval_induce, R.eval_induce, D.difference_induction]

variable [∀ i, Finite (D.aut i)]

/-- The invariant subspace in the distribution coordinates, with measure lines retained. -/
def fixedDist (i : D.Plus) : Submodule ℂ (B i).Space :=
  (invariant (D.aut i) (W i).forms).comap (B i).eval

/-- The complementary subspace of distributions with zero average. -/
def zeroMean (i : D.Plus) : Submodule ℂ (B i).Space :=
  (nonInvariant (D.aut i) (W i).forms).comap (B i).eval

omit [Fintype D.E] in
include R in
theorem mem_fixedDist (i : D.Plus) (d : (B i).Space) :
    d ∈ fixedDist B i ↔ ∀ g ∈ D.aut i, ∀ x, (B i).eval d (g x) = (B i).eval d x := by
  have hd : (B i).eval d ∈ (W i).forms := (B i).range_eval ▸ LinearMap.mem_range_self _ d
  exact (mem_invariant _ _ (R.dualStable i) _).trans (and_iff_right hd)

omit [Fintype D.E] in
include R in
theorem mem_zeroMean (i : D.Plus) (d : (B i).Space) :
    d ∈ zeroMean B i ↔ ∀ x, (B i).eval d (average (D.aut i) x) = 0 := by
  have hd : (B i).eval d ∈ (W i).forms := (B i).range_eval ▸ LinearMap.mem_range_self _ d
  exact (mem_nonInvariant _ _ (R.dualStable i) _).trans (and_iff_right hd)

/-- Irrelevant inductions, inductions with zero mean, and differences of
inductions of the same invariant distribution. -/
def inductionRelations : Submodule ℂ (∀ e, (B (D.top e)).Space) :=
  (⨆ e, ⨆ r, LinearMap.range (R.induceAux B C e r)) ⊔
  (⨆ i, ⨆ p : D.Occurrence i, (zeroMean B i).map (R.induce B p)) ⊔
  (⨆ i, ⨆ p : D.Occurrence i, ⨆ q : D.Occurrence i,
    (fixedDist B i).map (R.induce B p - R.induce B q))

theorem map_inductionRelations :
    (R.inductionRelations B C).map (D.ellipticDist B).eval =
      D.relations (fun i => (W i).forms) (fun e r => (U e r).forms) := by
  simp only [inductionRelations, relations, Submodule.map_sup, Submodule.map_iSup]
  refine congrArg₂ (· ⊔ ·) (congrArg₂ (· ⊔ ·) ?_ ?_) ?_
  · refine iSup_congr fun e => iSup_congr fun r => ?_
    exact (D.ellipticDist B).map_range_transpose (C e r) (D.atIrrelevant e r)
      ((R.aux e r).comp (ContinuousLinearMap.proj e)) (fun y => R.aux_loc e r (y e))
  · refine iSup_congr fun i => iSup_congr fun p => ?_
    have hz : (zeroMean B i).map (B i).eval = nonInvariant (D.aut i) (W i).forms := by
      apply Submodule.map_comap_eq_of_le
      rw [(B i).range_eval]
      exact fun d hd => ((mem_nonInvariant _ _ (R.dualStable i) d).mp hd).1
    rw [← hz, ← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (Submodule.map · (zeroMean B i)) (LinearMap.ext (R.eval_induce B p))
  · refine iSup_congr fun i => iSup_congr fun p => iSup_congr fun q => ?_
    have hf : (fixedDist B i).map (B i).eval = invariant (D.aut i) (W i).forms := by
      apply Submodule.map_comap_eq_of_le
      rw [(B i).range_eval]
      exact fun d hd => ((mem_invariant _ _ (R.dualStable i) d).mp hd).1
    rw [← hf, ← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (Submodule.map · (fixedDist B i)) (LinearMap.ext (R.eval_induce_sub B p q))

theorem inductionRelations_eq :
    R.inductionRelations B C = ⨆ k, LinearMap.range (D.jetRelation B C R.equation k) := by
  apply Submodule.map_injective_of_injective (D.ellipticDist B).eval_injective
  rw [R.map_inductionRelations B C, D.relations_eq_iSup, Submodule.map_iSup]
  apply iSup_congr
  intro k
  symm
  refine ((D.ellipticDist B).map_range_transpose (D.equationDistributions B C k)
    (D.equationMap k) (R.equation k) (R.equation_loc k)).trans ?_
  cases k <;> rfl

end JetRestrictions
end Langlands.Endoscopy.SimultaneousTransfer.Diagram
