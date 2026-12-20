import Langlands.Endoscopy.GenericIntertwining.ShahidiCoefficient
import Langlands.Endoscopy.GenericIntertwining.WeylReduction

/-! # Regrouping local coefficients along a word of Weyl steps -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe k u v

namespace ShahidiGrade

/-- Express a local weight in the grading of a larger parabolic. -/
def regrade (i : ℕ+) (a : ShahidiGrade) : ShahidiGrade :=
  ⟨a.weight * i.val, Nat.mul_pos a.positive i.property, a.gamma⟩

theorem eval_regrade (i : ℕ+) (a : ShahidiGrade) (s : ℂ) :
    (a.regrade i).eval s = a.eval (i.val * s) := by
  simp only [eval, regrade, Nat.cast_mul, mul_assoc]

/-- Multiply all gamma functions with the given weight. An absent weight
contributes the constant function one. -/
def collect (g : List ShahidiGrade) (i : ℕ+) : ShahidiGrade where
  weight := i.val
  positive := i.property
  gamma t := (g.map fun a => if a.weight = i.val then a.gamma t else 1).prod

def index (a : ShahidiGrade) : ℕ+ := ⟨a.weight, a.positive⟩

theorem eval_collect_cons (a : ShahidiGrade) (g : List ShahidiGrade) (i : ℕ+) (s : ℂ) :
    (collect (a :: g) i).eval s =
      (if a.index = i then a.eval s else 1) * (collect g i).eval s := by
  by_cases h : a.index = i
  · rw [ite_eq_left h]
    subst i
    simp [collect, eval, index]
  · have h' : a.weight ≠ i.val := fun he => h (Subtype.ext he)
    simp [collect, eval, h, h']

private theorem prod_at_index (a : ShahidiGrade) (s : ℂ) (w : List ℕ+) (hn : w.Nodup) :
    (w.map fun i => if a.index = i then a.eval s else 1).prod =
      if a.index ∈ w then a.eval s else 1 := by
  induction w with
  | nil => simp
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.prod_cons, ih hw]
    by_cases h : a.index = i
    · simp [h, hi]
    · simp [h]

/-- Regrouping needs every occurring weight exactly once in the index
list. The grades themselves may have repetitions. -/
theorem prod_collect (g : List ShahidiGrade) (w : List ℕ+) (hn : w.Nodup)
    (hw : ∀ a ∈ g, a.index ∈ w) (s : ℂ) :
    ((w.map (collect g)).map fun a => a.eval s).prod = (g.map fun a => a.eval s).prod := by
  induction g with
  | nil => simp [Function.comp_def, collect, eval]
  | cons a g ih =>
    have ht := ih fun b hb => hw b (List.mem_cons_of_mem _ hb)
    simp only [List.map_map, Function.comp_def, eval_collect_cons] at ht ⊢
    rw [List.prod_map_mul, prod_at_index a s w hn, ite_eq_left (hw a List.mem_cons_self), ht,
      List.map_cons, List.prod_cons]

end ShahidiGrade

/-- Local grades and the multiple of the maximal parameter used in this step. -/
structure ShahidiStep (κ : Type k) where
  line : ArthurLine κ
  grades : List ShahidiGrade
  multiple : ℕ+

namespace ShahidiStep

variable {κ : Type k} (lam : κ → ℂˣ) (l : List (ShahidiStep κ))

def pieces (a : ShahidiStep κ) : List ShahidiGrade := a.grades.map (.regrade a.multiple)

/-- The scalar for this operator in its own local variable. -/
def coefficient (a : ShahidiStep κ) (s : ℂ) : ℂ :=
  a.line.shahidi lam a.grades 1 (a.multiple.val * s)

/-- One function for every requested grade of the full adjoint action. -/
def grouped (w : List ℕ+) : List ShahidiGrade :=
  w.map (ShahidiGrade.collect (l.flatMap pieces))

private theorem prod_steps (s : ℂ) :
    ((↑(((l.flatMap (fun a => a.line.roots)).map (RankOneFields.factor lam)).prod) : ℂ)⁻¹ *
      ((l.flatMap pieces).map fun b => b.eval s).prod) =
      (l.map fun a => a.coefficient lam s).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.map_append,
      List.prod_append, List.prod_append, Units.val_mul, mul_inv, mul_mul_mul_comm, ih,
      List.map_cons, List.prod_cons]
    simp only [coefficient, ArthurLine.shahidi, ArthurLine.weyl, pieces, List.map_map,
      Function.comp_def, ShahidiGrade.eval_regrade, one_mul]

/-- Use a permutation of inversion fields only in the Weyl scalar.
The list on the right retains the original order of the operators. -/
theorem product (x : ArthurLine κ)
    (hr : x.roots.Perm (l.flatMap fun a => a.line.roots))
    (w : List ℕ+) (hn : w.Nodup) (hw : ∀ b ∈ l.flatMap pieces, b.index ∈ w) (d z : ℂ) :
    x.shahidi lam (grouped l w) d z = (l.map fun a => a.coefficient lam (d * z)).prod := by
  unfold ArthurLine.shahidi ArthurLine.weyl grouped
  rw [(hr.map (RankOneFields.factor lam)).prod_eq, ShahidiGrade.prod_collect _ w hn hw]
  exact prod_steps lam l _

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [SecondCountableTopology G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {D P : Parabolic G}
    {a : Lift D P} {π : Representation ℂ D.M V} {U : Subgroup G} {χ : U →* ℂˣ}
    {J : (D.ind π).IntertwiningMap (P.ind (a.act π))}
    {Ω : Whittaker.functionals U χ (D.ind π)} {Ω' : Whittaker.functionals U χ (P.ind (a.act π))}

/-- An ordered integral reduction with the local coefficients gives the
coefficient for the maximal parabolic in its own grading. -/
theorem comparison (x : ArthurLine κ)
    (hr : x.roots.Perm (l.flatMap fun r => r.line.roots))
    (w : List ℕ+) (hn : w.Nodup) (hw : ∀ b ∈ l.flatMap pieces, b.index ∈ w) (d z : ℂ)
    (h : a.HasReduction π J Ω Ω' (l.map fun r => r.coefficient lam (d * z))) (f : D.sections π) :
    LocalCoefficientAt (x.shahidi lam (grouped l w) d z) (Ω.val f) (Ω'.val (J f)) := by
  rw [product lam l x hr w hn hw]
  exact h.coefficient f

end ShahidiStep

end Langlands.Endoscopy.GenericIntertwining
