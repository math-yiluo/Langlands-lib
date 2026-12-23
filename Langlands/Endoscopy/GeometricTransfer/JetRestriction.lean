import Langlands.Endoscopy.GeometricTransfer.JetFiltration
import Langlands.Endoscopy.GeometricTransfer.JetKernel

/-! # Local equations from Levi restrictions and changes of identification -/

noncomputable section
open Topology
set_option autoImplicit false
namespace Langlands.Endoscopy.SimultaneousTransfer.Diagram
open GeometricTransfer
universe u v w a b c
variable (D : Diagram.{u,v,w}) (W : ∀ i, JetModel.{_,a,b} (D.stable i).Q)
  (U : ∀ e r, JetModel.{_,a,b} (D.auxiliary e r).Q)

/-- Local maps for the two sorts of restrictions and the automorphisms of pairs. -/
structure JetRestrictions where
  restrict : ∀ e r, (W (D.top e)).Space →L[ℂ] (W (D.pair e r)).Space
  aux : ∀ e r, (W (D.top e)).Space →L[ℂ] (U e r).Space
  action : ∀ i, D.aut i → (W i).Space →L[ℂ] (W i).Space
  restrict_loc : ∀ e r x, (W (D.pair e r)).loc (D.restrict e r x) = restrict e r ((W (D.top e)).loc x)
  aux_loc : ∀ e r x, (U e r).loc (D.auxRestrict e r x) = aux e r ((W (D.top e)).loc x)
  action_loc : ∀ i (g : D.aut i) x, (W i).loc (g.val x) = action i g ((W i).loc x)

namespace JetRestrictions
variable {D W U} (R : D.JetRestrictions W U)

local instance topAdd {X : Type*} [AddCommGroup X] [Module ℂ X] (J : JetModel X) :
    IsTopologicalAddGroup J.Space :=
  IsInducing.isTopologicalAddGroup J.coeff.toLinearMap.toAddMonoidHom J.closed.isInducing

local instance topSmul {X : Type*} [AddCommGroup X] [Module ℂ X] (J : JetModel X) :
    ContinuousSMul ℂ J.Space :=
  J.closed.isInducing.continuousSMul continuous_id (map_smul J.coeff _ _)

include R in
theorem dualStable (i : D.Plus) : DualStable (D.aut i) (W i).forms := by
  rintro g hg _ ⟨d, rfl⟩
  refine ⟨d.comp (R.action i ⟨g, hg⟩), ?_⟩
  apply LinearMap.ext
  intro x
  exact congrArg d (R.action_loc i ⟨g, hg⟩ x).symm

abbrev Tuple (D : Diagram.{u,v,w}) (W : ∀ i, JetModel.{_,a,b} (D.stable i).Q) :=
  ∀ e, (W (D.top e)).Space

def occurrence {i : D.Plus} : D.Occurrence i → (Tuple D W →L[ℂ] (W i).Space)
  | .top e => ContinuousLinearMap.proj e
  | .levi e r => (R.restrict e r).comp (ContinuousLinearMap.proj e)

theorem occurrence_loc {i : D.Plus} (p : D.Occurrence i) (y : D.Elliptic) :
    (W i).loc (D.atPair p y) = R.occurrence p (D.localTuple W y) := by
  cases p with
  | top e => rfl
  | levi e r => exact R.restrict_loc e r _

variable [∀ i, Finite (D.aut i)]

def mean (i : D.Plus) : (W i).Space →L[ℂ] (W i).Space :=
  let _ := Fintype.ofFinite (D.aut i)
  (Fintype.card (D.aut i) : ℂ)⁻¹ • ∑ g, R.action i g

theorem mean_loc (i : D.Plus) (x : (D.stable i).Q) :
    (W i).loc (average (D.aut i) x) = R.mean i ((W i).loc x) := by
  let _ := Fintype.ofFinite (D.aut i)
  simp only [average, mean, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    smul_apply, sum_apply]
  exact congrArg ((Fintype.card (D.aut i) : ℂ)⁻¹ • ·)
    (Finset.sum_congr rfl fun g _ => R.action_loc i g x)

include R in
theorem average_zero (i : D.Plus) (x : (D.stable i).Q) (hx : (W i).loc x = 0) :
    (W i).loc (average (D.aut i) x) = 0 := by rw [R.mean_loc, hx, map_zero]

/-- The local equations use the same projection to invariants in every occurrence. -/
def equation : ∀ k, Tuple D W →L[ℂ] (D.equationModel W U k).Space
  | .irrelevant e r => (R.aux e r).comp (ContinuousLinearMap.proj e)
  | .fixedPart i p => R.occurrence p - (R.mean i).comp (R.occurrence p)
  | .common i p q => (R.mean i).comp (R.occurrence p - R.occurrence q)

theorem equation_loc (k : D.Equation) (y : D.Elliptic) :
    (D.equationModel W U k).loc (D.equationMap k y) = R.equation k (D.localTuple W y) := by
  cases k with
  | irrelevant e r => exact R.aux_loc e r _
  | fixedPart i p =>
    change (W i).loc (residual (D.aut i) (D.atPair p y)) =
      R.occurrence p (D.localTuple W y) - R.mean i (R.occurrence p (D.localTuple W y))
    rw [residual_apply, map_sub, R.mean_loc, R.occurrence_loc]
  | common i p q =>
    change (W i).loc (average (D.aut i) (D.atPair p y - D.atPair q y)) =
      R.mean i (R.occurrence p (D.localTuple W y) - R.occurrence q (D.localTuple W y))
    rw [R.mean_loc, map_sub, R.occurrence_loc, R.occurrence_loc]

variable [Fintype D.E]

theorem kernel (B : ∀ i, JetModel.Distributions.{_,a,b,c} (W i))
    (C : ∀ e r, JetModel.Distributions.{_,a,b,c} (U e r))
    {P : JetModel D.source.Q} (A : P.Distributions) (F : D.JetFiltration W U)
    (cov : D.Covered) (T : D.source.Q →ₗ[ℂ] D.Elliptic) (hT : LinearMap.range T = D.projected)
    (L : P.Space →L[ℂ] Tuple D W) (comm : ∀ x, D.localTuple W (T x) = L (P.loc x)) :
    LinearMap.ker (D.jetSum B A L) = ⨆ k, LinearMap.range (D.jetRelation B C R.equation k) :=
  D.jetSum_kernel B C A T L comm R.equation R.equation_loc
    (F.local_image cov P T hT L comm R.equation R.equation_loc)

end JetRestrictions
end Langlands.Endoscopy.SimultaneousTransfer.Diagram
