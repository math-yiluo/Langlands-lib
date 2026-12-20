import Langlands.Endoscopy.GenericIntertwining.PairExchange
import Langlands.Endoscopy.GenericIntertwining.SignedFactors
import Langlands.Endoscopy.GenericIntertwining.ClassicalNormalization

/-! # Assembly of nonarchimedean Artin factors over the signed inversions -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter InversionProduct SignedPermutation ClassicalTable
open Langlands.LocalFactor.CommonClosure Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.NonabelianSystem
open scoped _root_.Topology

universe u v

/-- Common character and field data for the two kinds of positive steps. -/
structure PairAssembly {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F) (m : ℕ) where
  e : ReciprocityFamily F
  ε : Assignment.{u,v} F
  system : IsSystem F e ε
  ψ : AdditiveCharacter F E
  μ : SelfDualMeasure F E ψ
  ν : ∀ k : InversionField F E, SelfDualMeasure F k.val (traceCharacter F E k.val k.property ψ)
  L : InversionField F E
  n₀ : ℕ
  pair : ↥(pairs m) → Bool → PairExchange.{u,v} F E
  block : Fin m → PairMaximal.{u,v} F E
  base : ∀ i, (block i).L = L
  dim : ∀ i, (block i).n₀ = n₀

namespace PairAssembly

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {m : ℕ}
  (x : PairAssembly.{u,v} F E m)

def lam := InversionField.constants F E x.e x.ε x.system x.ψ x.μ x.ν

/-- Undo induction on the tensor pairs for the signed product calculation. -/
def factors : SignedFactors m where
  pair p b := PairExchange.factor F E x.e x.ε x.system x.ψ x.ν (x.pair p b)
  block i := PairMaximal.maximal F E x.e x.ε x.system x.ψ x.μ x.ν (x.block i)
  n₀ := x.n₀
  extension := x.lam x.L
  dim := x.dim
  ext i := congrArg x.lam (x.base i)

variable (d : Direction m)

def slope : Root m → ℂ
  | .inl (p, b) => d.slope p b
  | .inr i => d.val i

/-- Each summand uses the Euler and epsilon functions on the ground field. -/
def line : Root m → ArthurLine (InversionField F E)
  | .inl (p, b) => PairExchange.line F E x.e x.ε x.system x.ψ x.μ (x.pair p b) (d.slope p b)
  | .inr i => PairMaximal.line F E x.e x.ε x.system x.ψ x.μ (x.block i) (d.val i)

def grades : Root m → List ShahidiGrade
  | .inl (p, b) => PairExchange.grades F E x.e x.ε x.system x.ψ x.μ (x.pair p b)
  | .inr i => PairMaximal.grades F E x.e x.ε x.system x.ψ x.μ (x.block i)

def correction : Root m → ℂˣ
  | .inl (p, b) => PairExchange.correction F E x.e x.ε x.system x.ψ x.μ x.ν (x.pair p b)
  | .inr _ => 1

theorem matches_step (r : Root m) :
    (x.line d r).Matches x.lam (x.factors.table.step d r) (x.correction r) := by
  rcases r with ⟨p, b⟩ | i
  · rw [ClassicalTable.step, SignedFactors.exchange]
    exact PairExchange.matches_step F E x.e x.ε x.system x.ψ x.μ x.ν (x.pair p b)
      (d.slope p b) (d.slope_ne p b)
  · rw [ClassicalTable.step, SignedFactors.maximal]
    exact PairMaximal.matches_step F E x.e x.ε x.system x.ψ x.μ x.ν (x.block i) (d.val i) (d.ne i)

theorem shahidi_eq (r : Root m) (z : ℂ) :
    (x.line d r).shahidi x.lam (x.grades r) (slope d r) z =
      (x.factors.table.step d r).coefficient z := by
  rcases r with ⟨p, b⟩ | i
  · rw [ClassicalTable.step, SignedFactors.exchange]
    exact PairExchange.shahidi_eq F E x.e x.ε x.system x.ψ x.μ x.ν (x.pair p b)
      (d.slope p b) (d.slope_ne p b) z
  · rw [ClassicalTable.step, SignedFactors.maximal]
    exact PairMaximal.shahidi_eq F E x.e x.ε x.system x.ψ x.μ x.ν (x.block i)
      (d.val i) (d.ne i) z

/-- The three comparisons on the whole adjoint factor and the partition of
its inversion fields suffice. All individual step matches are derived. -/
def reduction {l : List (Root m)} {A : ArthurLine (InversionField F E)}
    (hA : A.Decomposes l (x.line d)) : ArthurReduction x.factors.table d l A x.lam where
  factor := x.line d
  correction := x.correction
  decompose := hA
  match_step r _ := x.matches_step d r

/-- Ordered ground-field coefficients, allowing the gamma lists to be
specified independently of the pairs. -/
def coefficients (g : Root m → List ShahidiGrade) (l : List (Root m)) (z : ℂ) : List ℂ :=
  l.map fun r => (x.line d r).shahidi x.lam (g r) (slope d r) z

theorem coefficients_eq (l : List (Root m)) (z : ℂ) :
    x.coefficients d x.grades l z = x.factors.table.coefficients d l z := by
  exact List.map_congr_left fun r _ => x.shahidi_eq d r z

/-- Transport of Euler weights under the signed permutation. -/
structure Transport (σ : SignedPermutation m) : Prop where
  pairs : ∀ i j, i < j → ∀ a b,
    x.factors.table.W (σ.act (i, a)) (σ.act (j, b)) = x.factors.table.W (i, a) (j, b)
  residual : ∀ i, x.factors.table.D (σ.act i) = x.factors.table.D i

variable {x d} {σ : SignedPermutation m} {l : List (Root m)} {A : ArthurLine (InversionField F E)}

theorem Transport.stable (h : x.Transport σ) : x.factors.table.Stable σ :=
  x.factors.stable σ h.pairs h.residual

/-- The product of the induced Artin coefficients times the Arthur scalar
extends holomorphically with value one at the origin. -/
theorem extends_one (hA : A.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ) :
    LocalFactor.ExtendsAtZero ((fun z => (x.coefficients d x.grades l z).prod) * A.scalar x.lam) 1 := by
  simp only [coefficients_eq]
  exact (x.reduction d hA).extends_one h.stable hl he

end PairAssembly

end Langlands.Endoscopy.GenericIntertwining
