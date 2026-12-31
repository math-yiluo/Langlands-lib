import Langlands.Representation.CuspidalInduction.DepthGeometry
import Langlands.Representation.CuspidalInduction.CoverCore

/-! Splittings on a union of subgroups (Appendix A, Definition A.2).
The conjugation identity for the unit enforces agreement on overlaps. -/
noncomputable section
namespace CuspidalInduction.Cover
universe uk
variable {κ : Type uk} [Field κ]
open Langlands Filter Topology
open scoped NNReal
variable {G E T V : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
  [AddCommGroup V] [Module κ V] {q : E →* G} {K L : T → Subgroup G}

structure SectionAt (q : E →* G) (K : T → Subgroup G) where
  lift : ∀ x, K x →* E
  cont : ∀ x, Continuous (lift x)
  proj : ∀ x a, q (lift x a) = a.val
  equiv : ∀ (e : E) (x y : T) (a : K x) (b : K y),
    b.val = q e * a.val * (q e)⁻¹ → lift y b = e * lift x a * e⁻¹

theorem SectionAt.overlap (j : SectionAt q K) {x y : T} (a : K x) (b : K y)
    (eq : b.val = a.val) : j.lift y b = j.lift x a := by
  simpa using j.equiv 1 x y a b (by simp [eq])

def SectionAt.restrict (j : SectionAt q L) (f : T → T) (le : ∀ x, K x ≤ L (f x)) :
    SectionAt q K where
  lift x := (j.lift (f x)).comp (Subgroup.inclusion (le x))
  cont x := (j.cont (f x)).comp (continuous_subtype_val.subtype_mk _)
  proj x a := j.proj (f x) (Subgroup.inclusion (le x) a)
  equiv e x y a b eq := j.equiv e (f x) (f y) (Subgroup.inclusion (le x) a)
    (Subgroup.inclusion (le y) b) eq

def Hit (q : E →* G) (π : Representation κ E V) (K : T → Subgroup G) (x : T) : Prop :=
  ∃ j : SectionAt q K, ∃ v : V, v ≠ 0 ∧ ∀ a : K x, π (j.lift x a) v = v

theorem Hit.of_cover {π : Representation κ E V} {x y : T} (hit : Hit q π L y)
    (all : ∀ z, ∃ w, K z ≤ L w) (sub : K x ≤ L y) : Hit q π K x := by
  choose f h using all
  obtain ⟨j,v,n,fix⟩ := hit
  refine ⟨j.restrict f h,v,n,fun a => ?_⟩
  change π (j.lift (f x) (Subgroup.inclusion (h x) a)) v = v
  rw [j.overlap (Subgroup.inclusion sub a) (Subgroup.inclusion (h x) a) rfl]
  exact fix _

theorem Hit.move {π : Representation κ E V} {x y : T} (hit : Hit q π K x) (e : E)
    (m : MovesGroup (q e) (K x) (K y)) : Hit q π K y := by
  obtain ⟨j,v,n,fix⟩ := hit
  refine ⟨j,π e v,?_,fun b => ?_⟩
  · intro bad
    apply n
    simpa [← Module.End.mul_apply,← map_mul] using congrArg (π e⁻¹) bad
  let a := (q e)⁻¹*b.val*q e
  have eq : q e*a*(q e)⁻¹=b.val := by simp [a,mul_assoc]
  let c : K x := ⟨a,(m a).mpr (by rw [eq]; exact b.property)⟩
  rw [j.equiv e x y c b eq.symm,← Module.End.mul_apply,← map_mul,
    inv_mul_cancel_right,map_mul,Module.End.mul_apply,fix]

def Appears (j : SectionAt q K) (π : Representation κ E V) : Prop :=
  ∃ x : T, ∃ v : V, v ≠ 0 ∧ ∀ a : K x, π (j.lift x a) v = v

def Common (j k : SectionAt q K) (x y : T) : Prop :=
  ∀ (a : K x) (b : K y), a.val = b.val → j.lift x a = k.lift y b

end CuspidalInduction.Cover
