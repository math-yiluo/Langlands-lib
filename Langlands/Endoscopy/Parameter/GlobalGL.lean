import Langlands.Endoscopy.Parameter.LocalGL
import Langlands.Endoscopy.Parameter.ConjugateDuality
import Mathlib.Data.PNat.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-! # Formal general linear parameters and their localization (Mok §2.3) -/

noncomputable section
namespace Langlands.Endoscopy.Parameter.GlobalGL

universe u v

/-- Input of unitary cuspidal isomorphism classes by rank, with `(μᶜ)ᵛ`. -/
structure CuspidalData where
  Class : ℕ+ → Type u
  dual : ∀ m, Class m → Class m
  involutive : ∀ m, Function.Involutive (dual m)

/-- A rank `m` label tensored with the irreducible Arthur factor of dimension `n`. -/
structure Block (C : ℕ+ → Type u) where
  m : ℕ+
  label : C m
  n : ℕ+

variable {C : ℕ+ → Type u}

def Block.degree (b : Block C) : ℕ := (b.m : ℕ) * (b.n : ℕ)

/-- Ordered exponents for a block, from `(n-1)/2` down to `-(n-1)/2`. -/
def exponents (n : ℕ+) : List ℚ :=
  (List.range n).map fun j => ((n : ℕ) - (1 : ℚ)) / 2 - (j : ℚ)

abbrev FormalSum (C : ℕ+ → Type u) := Multiset (Block C)

def degree (s : FormalSum C) : ℕ := (s.map Block.degree).sum

def multiplicity (s : FormalSum C) (b : Block C) : ℕ := by
  classical
  exact s.count b

def Generic (s : FormalSum C) : Prop := ∀ b ∈ s, b.n = 1

abbrev OfDegree (A : CuspidalData) (N : ℕ) := {s : FormalSum A.Class // degree s = N}

def dualBlock (A : CuspidalData) (b : Block A.Class) : Block A.Class :=
  ⟨b.m, A.dual b.m b.label, b.n⟩

def dual (A : CuspidalData) (s : FormalSum A.Class) : FormalSum A.Class :=
  s.map (dualBlock A)

def SelfDual (A : CuspidalData) (s : FormalSum A.Class) : Prop := dual A s = s

def Elliptic (A : CuspidalData) (s : FormalSum A.Class) : Prop :=
  s.Nodup ∧ ∀ b ∈ s, dualBlock A b = b

variable {k : LocalKind} {W : Type v} [Group W] [TopologicalSpace W]

abbrev LocalLabel (k : LocalKind) (W : Type v) [Group W] [TopologicalSpace W] (m : ℕ+) :=
  LClass k W m

/-- The local GL correspondence on the supplied cuspidal classes at one place of E. -/
abbrev Components (A : CuspidalData) (k : LocalKind) (W : Type v) [Group W]
    [TopologicalSpace W] := ∀ m, A.Class m → LocalLabel k W m

variable {A : CuspidalData.{u}}

def localize (f : Components A k W) (s : FormalSum A.Class) : FormalSum (LocalLabel k W) :=
  s.map fun b => ⟨b.m, f b.m b.label, b.n⟩

/-- Ordered by the two places `w, w̄` after identification with the base completion. -/
def localizeSplit (f g : Components A k W) (s : FormalSum A.Class) :=
  (localize f s, localize g s)

/-- Conjugate the Weil coordinate alone. -/
def onL (k : LocalKind) (D : ConjugationData W) : ConjugationData (LSource k W) := by
  cases k
  · exact D
  · exact D.prodTrivial SL₂

/-- `y` is the contragredient of `x` pulled back by the Weil conjugation. -/
def DualClasses (D : ConjugationData W) {m : ℕ+} (x y : LocalLabel k W m) : Prop :=
  ∀ φ ρ : LRep k W m, lClassOf φ = x → lClassOf ρ = y →
    ∃ B : ComplexGL m, ∀ t : LSource k W,
      B.val * (ρ.val t).val = (((φ.val ((onL k D).c t))⁻¹).val).transpose * B.val

/-- Match occurrences at equal ranks and equal Arthur dimensions. -/
def DualBlocks (D : ConjugationData W) (b b' : Block (LocalLabel k W)) : Prop :=
  ∃ (m n : ℕ+) (x y : LocalLabel k W m),
    b = ⟨m, x, n⟩ ∧ b' = ⟨m, y, n⟩ ∧ DualClasses D x y

def DualSums (D : ConjugationData W) (s t : FormalSum (LocalLabel k W)) : Prop :=
  Multiset.Rel (DualBlocks D) s t

/-- Compatibility of the supplied local correspondence with global conjugate duality.
Use the same component twice at a nonsplit place and opposite components at a split place. -/
def Compatible (D : ConjugationData W) (f g : Components A k W) : Prop :=
  ∀ m μ, DualClasses D (f m μ) (g m (A.dual m μ))

open Polynomial in
/-- Matrix of `Sym^(n-1)` on `e₀^(n-1-j) e₁^j`, dehomogenized at `e₀ = 1`. -/
def arthurEntry (n : ℕ+) (a : SL₂) (i j : Fin n) : ℂ :=
  (((Polynomial.C (a.val 0 0) + Polynomial.C (a.val 1 0) * X) ^ ((n : ℕ) - 1 - j.val)) *
    (Polynomial.C (a.val 0 1) + Polynomial.C (a.val 1 1) * X) ^ j.val).coeff i.val

/-- Tensor formula on `LSource × SL₂`, in the product basis. -/
def TensorFormula (m n : ℕ+) (φ : LRep k W m) (ψ : AHom k W ((m : ℕ) * (n : ℕ))) : Prop :=
  ∀ (t : LSource k W) (a : SL₂) (i j : Fin m) (r s : Fin n),
    (ψ (t, a)).val (finProdFinEquiv (i, r)) (finProdFinEquiv (j, s)) =
      (φ.val t).val i j * arthurEntry n a r s

/-- The enlarged local class space, without a boundedness requirement. -/
abbrev PlusRep (k : LocalKind) (W : Type v) [Group W] [TopologicalSpace W] (N : ℕ) :=
  {ψ : AHom k W N // IsRepresentation ψ}

abbrev plusSetoid (k : LocalKind) (W : Type v) [Group W] [TopologicalSpace W] (N : ℕ) :=
  conjugacy (fun ψ : PlusRep k W N => fun t => ψ.val t)

abbrev PlusClass (k : LocalKind) (W : Type v) [Group W] [TopologicalSpace W] (N : ℕ) :=
  Quotient (plusSetoid k W N)

/-- The same output class must work in every basis for the local L-parameter. -/
def RealizesBlock (b : Block (LocalLabel k W)) (c : PlusClass k W b.degree) : Prop :=
  ∀ φ : LRep k W b.m, lClassOf φ = b.label →
    ∃ ψ : PlusRep k W b.degree, Quotient.mk (plusSetoid k W b.degree) ψ = c ∧
      TensorFormula b.m b.n φ ψ.val

end Langlands.Endoscopy.Parameter.GlobalGL
