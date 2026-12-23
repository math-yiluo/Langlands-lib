import Langlands.Stabilization.Global.StandardRows

/-! # Integral inversion of the local standard-module multiplicities -/

noncomputable section
set_option autoImplicit false
open scoped Classical
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean

namespace Langlands.Stabilization.Global
universe i r k z y t

namespace LocalFamily.Expansion
variable {A : LocalFamily.{i,r}} (P : Expansion.{i,r,k,z} A)

/-- Character of a standard module as its head with multiplicity one and
strictly lower irreducible constituents in the same finite class. -/
structure Composition where
  Std : Type i
  coord : Std → A.E
  block : ∀ a, InducingBlock.{y,t} (A.volume (coord a)) (A.Q (coord a))
  label : ∀ a, (block a).Label
  quotient : ∀ a, TestAction.{z} (A.volume (coord a)) (A.Q (coord a))
  irreducible : ∀ a, IsTopologicallyIrreducible (quotient a).π
  norm : Std → ℝ
  dim : Std → ℕ
  Class : Type i
  key : Std → Class
  finite : ∀ c, {a | key a = c}.Finite
  rest : Std → Finset Std
  mult : Std → Std → ℕ
  constituents : ∀ a, ∀ b ∈ rest a, 0 < mult a b ∧ norm b < norm a ∧
    coord b = coord a ∧ key b = key a
  lead : P.I → Std
  ambient : ∀ l, coord (lead l) = P.coord l
  head : ∀ l (g : ∀ m, ↥(A.Q m)), operatorTrace ((P.rep l).act (g (P.coord l))) =
    operatorTrace ((quotient (lead l)).act (g (coord (lead l))))
  formula : ∀ a (g : ∀ m, ↥(A.Q m)), (block a).standard (label a) (g (coord a)) =
    operatorTrace ((quotient a).act (g (coord a))) +
      ∑ b ∈ rest a, (mult a b : ℂ) * operatorTrace ((quotient b).act (g (coord b)))

namespace Composition
variable {P} (C : Composition.{i,r,k,z,y,t} P)

def applyRow (f : C.Std → ℂ) (a : C.Std) : ℂ :=
  f a + ∑ b ∈ C.rest a, (C.mult a b : ℂ) * f b

/-- An integral inverse on arbitrary functions, with finite support in
each row and the strict norm inequality away from the diagonal. -/
structure Inverse (n : C.Std → C.Std →₀ ℤ) : Prop where
  unit : ∀ a, n a a = 1
  lower : ∀ a b, n a b ≠ 0 → b ≠ a → C.norm b < C.norm a
  ambient : ∀ a b, n a b ≠ 0 → C.coord b = C.coord a
  same : ∀ a b, n a b ≠ 0 → C.key b = C.key a
  inverts : ∀ (f : C.Std → ℂ) a, f a = ∑ b ∈ (n a).support, (n a b : ℂ) * C.applyRow f b

/-- Specialize the inverse to the actual quotient traces. -/
def standards {n : C.Std → C.Std →₀ ℤ} (h : C.Inverse n) : Standards.{i,r,k,z,y,t} P where
  Std := C.Std
  coord := C.coord
  block := C.block
  label := C.label
  norm := C.norm
  dim := C.dim
  lead := C.lead
  n l := n (C.lead l)
  unit l := h.unit _
  lower l := h.lower _
  ambient l a ha := (h.ambient _ _ ha).trans (C.ambient l)
  formula l g := by
    rw [C.head]
    refine (h.inverts (fun a => operatorTrace ((C.quotient a).act (g (C.coord a)))) (C.lead l)).trans ?_
    exact Finset.sum_congr rfl fun a _ => congrArg (fun z => (n (C.lead l) a : ℂ) * z)
      (C.formula a g).symm
  Class := C.Class
  key := C.key
  same l := h.same _

end Composition
end LocalFamily.Expansion

/-- The inverse transition used before the expansion in lifted characters. -/
def StandardTransitionStatement : Prop :=
  ∀ {A : LocalFamily.{i,r}} {P : LocalFamily.Expansion.{i,r,k,z} A}
    (C : LocalFamily.Expansion.Composition.{i,r,k,z,y,t} P),
    ∃ n, C.Inverse n

end Langlands.Stabilization.Global
