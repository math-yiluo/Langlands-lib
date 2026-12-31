import Langlands.Representation.CuspidalInduction.CoverAgreement

/-! A single section on the union as in Definition A.2. There is
no group law on the union. Multiplication is local to each point. -/
noncomputable section
namespace CuspidalInduction.Cover
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
variable {G E T V : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G} {K : T → Subgroup G}

def domain (K : T → Subgroup G) : Set G := {g | ∃ x, g ∈ K x}

omit [TopologicalSpace G] in
theorem domain_eq (K : T → Subgroup G) : domain K = ⋃ x, (K x : Set G) := by
  ext g
  exact Set.mem_iUnion.symm

def intoDomain (x : T) (a : K x) : domain K := ⟨a.val,x,a.property⟩

structure UnionSection (q : E →* G) (K : T → Subgroup G) where
  value : domain K → E
  proj : ∀ a, q (value a) = a.val
  equiv : ∀ (e : E) (a b : domain K), b.val = q e * a.val * (q e)⁻¹ →
    value b = e * value a * e⁻¹
  cont : ∀ x : T, Continuous (fun a : K x => value (intoDomain x a))
  mul : ∀ x : T, ∀ a b : K x, value (intoDomain x (a * b)) =
    value (intoDomain x a) * value (intoDomain x b)

def UnionSection.restrict (j : UnionSection q K) : SectionAt q K where
  lift x :=
    { toFun := fun a => j.value (intoDomain x a)
      map_one' := by
        have h := j.mul x 1 1
        rw [one_mul] at h
        exact mul_left_cancel (show j.value (intoDomain x (1 : K x)) *
          j.value (intoDomain x (1 : K x)) = j.value (intoDomain x (1 : K x)) * 1 by
          rw [mul_one]; exact h.symm)
      map_mul' := j.mul x }
  cont := j.cont
  proj x a := j.proj (intoDomain x a)
  equiv e x y a b := j.equiv e (intoDomain x a) (intoDomain y b)

def SectionAt.gluedValue (j : SectionAt q K) (a : domain K) : E :=
  let h : ∃ x, a.val ∈ K x := a.property
  j.lift h.choose ⟨a.val,h.choose_spec⟩

theorem SectionAt.evaluate (j : SectionAt q K) (x : T) (a : K x) :
    j.gluedValue (intoDomain x a) = j.lift x a := by
  unfold gluedValue
  exact j.overlap a _ rfl

def SectionAt.glue (j : SectionAt q K) : UnionSection q K where
  value := j.gluedValue
  proj a := by
    obtain ⟨g,x,hx⟩ := a
    change q (j.gluedValue (intoDomain x ⟨g,hx⟩)) = g
    rw [j.evaluate]
    exact j.proj _ _
  equiv e a b eq := by
    obtain ⟨g,x,hx⟩ := a
    obtain ⟨k,y,hy⟩ := b
    change j.gluedValue (intoDomain y ⟨k,hy⟩) = e * j.gluedValue (intoDomain x ⟨g,hx⟩) * e⁻¹
    rw [j.evaluate,j.evaluate]
    exact j.equiv _ _ _ _ _ eq
  cont x := by
    have hf : (fun a : K x => j.gluedValue (intoDomain x a)) = j.lift x :=
      funext (j.evaluate x)
    rw [hf]
    exact j.cont x
  mul x a b := by simp only [j.evaluate,map_mul]

def sections (q : E →* G) (K : T → Subgroup G) : SectionAt q K ≃ UnionSection q K where
  toFun := SectionAt.glue
  invFun := UnionSection.restrict
  left_inv j := by
    apply SectionAt.ext
    intro x g hg
    exact (mem_agreement (x := x) ⟨g,hg⟩).mpr (j.evaluate x ⟨g,hg⟩)
  right_inv j := by
    have h : j.restrict.glue.value = j.value := by
      funext a
      obtain ⟨g,x,hx⟩ := a
      exact j.restrict.evaluate x ⟨g,hx⟩
    cases j
    congr

variable [AddCommGroup V] [Module κ V]
theorem occurs_iff (j : SectionAt q K) (π : Representation κ E V) :
    Appears j π ↔ ∃ x : T, ∃ v : V, v ≠ 0 ∧ ∀ a : K x,
      π ((sections q K j).value (intoDomain x a)) v = v := by
  change Appears j π ↔ ∃ x : T, ∃ v : V, v ≠ 0 ∧ ∀ a : K x,
      π (j.gluedValue (intoDomain x a)) v = v
  simp only [Appears,j.evaluate]

end CuspidalInduction.Cover
