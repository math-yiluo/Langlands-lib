import Langlands.Endoscopy.GenericIntertwining.ArchimedeanMaximal
import Langlands.Endoscopy.GenericIntertwining.ClassicalNormalization

/-! # The ordered archimedean coefficient and the Arthur scalar -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors

open Filter InversionProduct SignedPermutation ClassicalTable
open scoped _root_.Topology

universe u

/-- Data for every signed tensor, and for each positive single block.
The two labels of a tensor can be exchanged by duality. -/
structure Assembly {κ : Type u} (lam : κ → ℂˣ) (m : ℕ) where
  pair : Index m → Index m → TensorGrade lam
  block : Fin m → Maximal lam
  field : κ
  n₀ : ℕ
  dim : ∀ i, (block i).n₀ = n₀
  base : ∀ i, (block i).tensor.field = field
  swap : ∀ i j, (pair j i).source.L = (pair i j).source.dual
  flip : ∀ i j a b, (pair (i, !a) (j, !b)).source.L = (pair (j, b) (i, a)).source.L

namespace Assembly

variable {m : ℕ} {κ : Type u} {lam : κ → ℂˣ} (x : Assembly lam m)

def table : ClassicalTable m where
  pair i j := (x.pair i j).source.L
  tensor i := if i.2 then (x.block i.1).tensor.source.dual else (x.block i.1).tensor.source.L
  second i := if i.2 then (x.block i.1).second.dual else (x.block i.1).second.L
  pairEps i j := (x.pair i j).source.eps
  tensorEps i := (x.block i).tensor.source.eps
  secondEps i := (x.block i).second.eps
  rank i := (x.block i).k
  n₀ := x.n₀
  extension := lam x.field
  weyl i := (x.block i).maximal.weyl

theorem exchange (i j : Index m) : x.table.exchange i j = (x.pair i j).source := by
  simp only [ClassicalTable.exchange, table, x.swap i j]

theorem maximal (i : Fin m) : x.table.maximal i = (x.block i).maximal := by
  simp only [ClassicalTable.maximal, table, Bool.false_eq_true, ite_false, ite_true,
    Maximal.maximal, x.dim, x.base]

theorem stable (w : SignedPermutation m)
    (hp : ∀ i j : Index m, i.1 ≠ j.1 →
      (x.pair (w.act i) (w.act j)).source.L = (x.pair i j).source.L)
    (hr : ∀ i, x.table.D (w.act i) = x.table.D i) : x.table.Stable w where
  pairs i j hij := congrArg RegularL.value (hp i j hij)
  dual i j _ a b := congrArg RegularL.value (x.flip i j a b)
  residual := hr

variable (d : Direction m)

def slope : Root m → ℂ
  | .inl (p, b) => d.slope p b
  | .inr i => d.val i

def line : Root m → ArthurLine κ
  | .inl (p, b) => (x.pair (p.val.1, false) (p.val.2, b)).line (d.slope p b)
  | .inr i => (x.block i).line (d.val i)

def grades : Root m → List ShahidiGrade
  | .inl (p, b) => (x.pair (p.val.1, false) (p.val.2, b)).grades
  | .inr i => (x.block i).grades

def correction : Root m → ℂˣ
  | .inl (p, b) => (x.pair (p.val.1, false) (p.val.2, b)).correction
  | .inr _ => 1

theorem matches_step (r : Root m) :
    (x.line d r).Matches lam (x.table.step d r) (x.correction r) := by
  rcases r with ⟨p, b⟩ | i
  · rw [ClassicalTable.step, x.exchange]
    exact (x.pair (p.val.1, false) (p.val.2, b)).matches_step (d.slope p b) (d.slope_ne p b)
  · rw [ClassicalTable.step, x.maximal]
    exact (x.block i).matches_step (d.val i) (d.ne i)

theorem shahidi_eq (r : Root m) (z : ℂ) :
    (x.line d r).shahidi lam (x.grades r) (slope d r) z = (x.table.step d r).coefficient z := by
  rcases r with ⟨p, b⟩ | i
  · rw [ClassicalTable.step, x.exchange]
    exact (x.pair (p.val.1, false) (p.val.2, b)).shahidi_eq (d.slope p b) (d.slope_ne p b) z
  · rw [ClassicalTable.step, x.maximal]
    exact (x.block i).shahidi_eq (d.val i) (d.ne i) z

def reduction {l : List (Root m)} {A : ArthurLine κ} (hA : A.Decomposes l (x.line d)) :
    ArthurReduction x.table d l A lam where
  factor := x.line d
  correction := x.correction
  decompose := hA
  match_step r _ := x.matches_step d r

def coefficients (l : List (Root m)) (z : ℂ) : List ℂ :=
  l.map fun r => (x.line d r).shahidi lam (x.grades r) (slope d r) z

theorem coefficients_eq (l : List (Root m)) (z : ℂ) :
    x.coefficients d l z = x.table.coefficients d l z :=
  List.map_congr_left fun r _ => x.shahidi_eq d r z

theorem extends_one {w : SignedPermutation m} {l : List (Root m)} {A : ArthurLine κ}
    (hA : A.Decomposes l (x.line d)) (ht : x.table.Stable w)
    (hl : l.Nodup) (he : l.toFinset = inversions w) :
    LocalFactor.ExtendsAtZero ((fun z => (x.coefficients d l z).prod) * A.scalar lam) 1 := by
  simp only [coefficients_eq]
  exact (x.reduction d hA).extends_one ht hl he

end Assembly
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors
