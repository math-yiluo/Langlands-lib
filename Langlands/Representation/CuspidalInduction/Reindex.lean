import Langlands.Representation.CuspidalInduction.Assembly
import Langlands.Representation.CuspidalInduction.FullType
import Langlands.Representation.CuspidalInduction.Model
/-! Pull back each operator and its support, keeping the points and
depths untouched. In particular induction will be formed on the
original carrier, not on a chosen small representative. -/
noncomputable section
namespace CuspidalInduction.Refinements
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {A : SmoothRep.{uk,u,w} κ G} {B : SmoothRep.{uk,u,z} κ G}
    {seg : T → T → Set T} {K : T → ℝ≥0 → Subgroup G}
    (R : Refinements B seg K) (a : A.representation.Equiv B.representation)

def backOp (n : ℕ) (x : T) : Module.End κ A :=
  a.toLinearEquiv.symm.toLinearMap.comp ((R.P n x).comp a.toLinearEquiv.toLinearMap)

theorem back_eq (n : ℕ) (x : T) (v : A) :
    a.toLinearEquiv (R.backOp a n x v) = R.P n x (a.toLinearEquiv v) :=
  a.toLinearEquiv.apply_symm_apply _

theorem back_ne (n : ℕ) (x : T) : R.backOp a n x ≠ 0 ↔ R.P n x ≠ 0 := by
  constructor
  · intro hn zero
    apply hn
    ext v
    apply a.toLinearEquiv.injective
    rw [R.back_eq,zero]
    exact (map_zero _).symm
  intro hn zero
  apply hn
  ext w
  obtain ⟨v,rfl⟩ := a.toLinearEquiv.surjective w
  rw [← R.back_eq a,zero]
  exact map_zero _

theorem back_local (n : ℕ) (h : R.dim n = 0) : LocallyFiniteSupport (R.backOp a n) := by
  let j : {t : T // R.backOp a n t ≠ 0} → {t : T // R.P n t ≠ 0} :=
    fun x => ⟨x.val,(R.back_ne a n x.val).mp x.property⟩
  have inj : Function.Injective j := fun x y eq => Subtype.ext
    (congrArg (fun p : {t : T // R.P n t ≠ 0} => p.val) eq)
  exact (R.vertices n h).comp_injective inj

def reindex : Refinements A seg K where
  P := R.backOp a
  dim := R.dim
  nonzero n := (exists_congr fun x => R.back_ne a n x).mpr (R.nonzero n)
  equivariant n g x v := by
    have eq (u : A) : a.toLinearEquiv (A.representation g u) =
        B.representation g (a.toLinearEquiv u) := a.toIntertwiningMap.isIntertwining _ _ g u
    apply a.toLinearEquiv.injective
    rw [R.back_eq,eq,eq,R.back_eq,R.equivariant]
  idem n x v := by
    apply a.toLinearEquiv.injective
    rw [R.back_eq,R.back_eq,R.idem]
  convex n x z y h v := by
    apply a.toLinearEquiv.injective
    simp only [R.back_eq,R.convex n x z y h]
  initial x := by
    rintro _ ⟨v,rfl⟩
    rw [depth_preserved a]
    exact map_fixed a.symm (R.initial x (show R.P 0 x (a.toLinearEquiv v) ∈ (R.P 0 x).range
      from ⟨_,rfl⟩))
  refines n x v := by
    apply a.toLinearEquiv.injective
    rw [R.back_eq,R.back_eq,R.refines]
  drop := R.drop
  stopped n h := by
    obtain ⟨hz,e⟩ := R.stopped n h
    exact ⟨hz,funext fun x => by unfold backOp; rw [e]⟩
  vertices := R.back_local a

end CuspidalInduction.Refinements

namespace CuspidalInduction
variable {κ : Type uk} [Field κ]
open Langlands
open scoped NNReal
universe u v w z
variable {G : Type u} [Group G] [TopologicalSpace G]
    {T : Type v} [TopologicalSpace T] [MulAction G T]
    {A : SmoothRep.{uk,u,w} κ G} {B : SmoothRep.{uk,u,z} κ G}
    (M : Model A.representation) (N : Model B.representation)

theorem pull_natural {seg : T → T → Set T} {K : T → ℝ≥0 → Subgroup G}
    (R : Refinements M.obj seg K) (S : Refinements N.obj seg K)
    (h : ∀ d : M.obj.representation.Equiv N.obj.representation, ∀ n x v,
      d.toLinearEquiv (R.P n x v) = S.P n x (d.toLinearEquiv v))
    (a : A.representation.Equiv B.representation) (n : ℕ) (x : T) (v : A) :
    a.toLinearEquiv ((R.reindex M.iso).P n x v) =
      (S.reindex N.iso).P n x (a.toLinearEquiv v) := by
  let d := (M.iso.symm.trans a).trans N.iso
  apply N.iso.toLinearEquiv.injective
  refine (h d n x (M.iso.toLinearEquiv v)).trans ?_
  have e : d.toLinearEquiv (M.iso.toLinearEquiv v) = N.iso.toLinearEquiv (a.toLinearEquiv v) := by
    change N.iso.toLinearEquiv (a.toLinearEquiv (M.iso.toLinearEquiv.symm (M.iso.toLinearEquiv v))) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [e]
  exact (S.back_eq N.iso n x _).symm


end CuspidalInduction
