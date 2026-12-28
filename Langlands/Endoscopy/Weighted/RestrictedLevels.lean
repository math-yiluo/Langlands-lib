import Langlands.Endoscopy.Weighted.RestrictedOrbits

/-! # Stabilizer quotients on a finite set of places -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LangSubgroup.OrbitFamily
open Filter
universe u t
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V : Type u} {G : V → Type u} [∀ i, Group (G i)]
  {S : ∀ i, LangSubgroup (G i)} {J : V → Type u} [∀ i, CommGroup (J i)] {I : V → Type t}
  (R : OrbitFamily S J I) (K : ∀ i, Subgroup (J i))

/-- Adelic elements that belong to the given level at every place. -/
def productLevel : Subgroup R.center where
  carrier := {t | ∀ i, t i ∈ K i}
  one_mem' := fun i => (K i).one_mem
  mul_mem' := fun hx hy i => (K i).mul_mem (hx i) (hy i)
  inv_mem' := fun hx i => (K i).inv_mem (hx i)

/-- Stabilizer before restriction to degree zero. -/
def stabilizer (c : R.Members) : Subgroup R.center :=
  (MulAction.stabilizer (Adeles S) (R.rep c)).comap R.embed

theorem stabilizer_le (c : R.Members) (h : ∀ i, R.level i (c.val i) ≤ K i) :
    R.stabilizer c ≤ R.productLevel K := fun t ht i => h i ((R.fixes_iff c t).mp ht i)

variable (c : R.Members) (D : Finset V)

/-- The local cosets of the chosen subgroups by the induced stabilizers. -/
abbrev LevelLabels := ∀ i : D, K i.val ⧸ (R.level i.val (c.val i.val)).subgroupOf (K i.val)

def project : R.productLevel K →* R.LevelLabels K c D where
  toFun t i := QuotientGroup.mk (⟨t.val i.val, t.property i.val⟩ : K i.val)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem project_surjective : Function.Surjective (R.project K c D) := by
  classical
  intro q
  let k (i : V) : K i := if hi : i ∈ D then (q ⟨i, hi⟩).out else 1
  have hk : ∀ᶠ i in cofinite, (k i).val ∈ (S i).integral.comap (R.place i).embed := by
    filter_upwards [D.eventually_cofinite_notMem] with i hi
    rw [show k i = 1 from dite_eq_right hi]
    exact Subgroup.one_mem _
  let a : R.center := RestrictedProduct.mk (fun i => (k i).val) hk
  refine ⟨⟨a, fun i => (k i).property⟩, ?_⟩
  funext i
  change QuotientGroup.mk (k i.val) = q i
  rw [show k i.val = (q i).out from dite_eq_left i.property, QuotientGroup.out_eq']

variable (hout : ∀ i, i ∉ D → K i ≤ R.level i (c.val i))

include hout in
theorem ker_project : (R.project K c D).ker = (R.stabilizer c).subgroupOf (R.productLevel K) := by
  apply Subgroup.ext
  intro t
  change R.project K c D t = 1 ↔ R.embed t.val • R.rep c = R.rep c
  rw [R.fixes_iff]
  constructor
  · intro h i
    by_cases hi : i ∈ D
    · have hh := congrFun h ⟨i, hi⟩
      exact (QuotientGroup.eq_one_iff (N := (R.level i (c.val i)).subgroupOf (K i))
        (⟨t.val i, t.property i⟩ : K i)).mp hh
    · exact hout i hi (t.property i)
  · intro h
    funext i
    exact (QuotientGroup.eq_one_iff (N := (R.level i.val (c.val i.val)).subgroupOf (K i.val))
      (⟨t.val i.val, t.property i.val⟩ : K i.val)).mpr (h i.val)

include hout in
/-- Projection to the exceptional places gives the individual labels of the
adelic quotient. -/
def levelEquiv :
    (R.productLevel K ⧸ (R.stabilizer c).subgroupOf (R.productLevel K)) ≃* R.LevelLabels K c D :=
  (QuotientGroup.quotientMulEquivOfEq (R.ker_project K c D hout).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (R.project_surjective K c D))

include hout in
theorem stabilizer_index : (R.stabilizer c).relIndex (R.productLevel K) =
    ∏ i ∈ D, (R.level i (c.val i)).relIndex (K i) := by
  have h := Nat.card_congr (R.levelEquiv K c D hout).toEquiv
  unfold LevelLabels at h
  rw [Nat.card_pi] at h
  exact h.trans (Finset.prod_coe_sort D (fun i => (R.level i (c.val i)).relIndex (K i)))

include hout in
theorem stabilizer_index_ne_zero
    (hi : ∀ i ∈ D, (R.level i (c.val i)).relIndex (K i) ≠ 0) :
    (R.stabilizer c).relIndex (R.productLevel K) ≠ 0 := by
  rw [R.stabilizer_index K c D hout]
  exact Finset.prod_ne_zero_iff.mpr hi

end Langlands.Endoscopy.Weighted.LangSubgroup.OrbitFamily
