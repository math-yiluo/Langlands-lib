import Langlands.Endoscopy.GlobalPacket.SourcePairs
import Langlands.Stabilization.StandardModel.AdjointSignProof
import Langlands.Stabilization.StandardModel.UnitaryDuality
import Langlands.Global.Factors.NumberFieldEquationGrouping

/-! # Block coordinates and local inputs for the adjoint calculation -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix NumberField
namespace Langlands.Endoscopy.GlobalPacket.Adjoint
open Langlands.Global Packet Parameter Generic Langlands.Stabilization.StandardModel
open ParameterImage
universe u f w p q

variable {W : Type w} [Group W] {L : MatrixLGroup W} {P : Type p} [Group P]
  {ψ : ParameterImage L P} {E : Type u} [Field E] [NumberField E]
  [CompactSpace (AdeleQuotient E)] {c : E ≃+* E} {s : Blocks c}

/-- Weight on the `a`-th line of the plane power of dimension `n`. -/
def weight (n : ℕ) (a : Fin n) : ℤ := (n : ℤ) - 1 - 2 * (a.val : ℤ)

/-- Equality of weight multisets before any root-number test. -/
def TensorWeights {I : Type*} (n : I → ℕ) (d e : ℕ) : Prop :=
  ∃ b : (Σ i, Fin (n i)) ≃ Fin d × Fin e,
    ∀ x, weight (n x.1) x.2 = weight d (b x).1 + weight e (b x).2

/-- Each mixed rectangle is oriented from odd length to even length. -/
def Mixed (i j : s.Index) : Prop := ¬Even (i.val.n : ℕ) ∧ Even (j.val.n : ℕ)

abbrev Column (T : ψ.AdjointBasis) := Σ k, Fin (T.factor k).l
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- The tensor decomposition on an adapted adjoint basis. The columns of
one multiplicity space may have different supports. -/
structure Model (s : Blocks c) (T : ψ.AdjointBasis) where
  proj : s.Index → Mat L.n
  complete : ∑ i, proj i = 1
  orthogonal : ∀ i j, proj i * proj j = if i = j then proj i else 0
  cell : Column T → s.Index × s.Index
  ordered : ∀ a, Even ((cell a).1.val.n : ℕ) → Even ((cell a).2.val.n : ℕ)
  support : ∀ a : Column T, ∀ b h, ∃ X Y : Mat L.n,
    T.vec a.1 (a.2,b,h) = proj (cell a).1 * X * proj (cell a).2 +
      proj (cell a).2 * Y * proj (cell a).1
  plane : ∀ k, (T.factor k).nu (-1) = -1 ↔ Even ((T.factor k).n : ℕ)
  parity : ∀ a : Column T, Even ((T.factor a.1).n : ℕ) ↔ Mixed (cell a).1 (cell a).2
  weights : ∀ i j, Mixed i j →
    TensorWeights (fun a : {a : Column T // cell a = (i,j)} => (T.factor a.val.1).n.val)
      i.val.n j.val.n

variable {T : ψ.AdjointBasis} (M : Model s T)

/-- A representative acts by the specified scalar on each standard summand. -/
def Model.Lift (x : A s.Index) (g : ψ.centralizer) : Prop :=
  ∀ i, g.val.val * M.proj i = parityCharacter (x i) • M.proj i ∧
    M.proj i * (g.val⁻¹).val = parityCharacter (x i) • M.proj i

/-- The lifted legal vectors represent exactly the components. -/
def Model.Presents (legal : A s.Index → Prop) : Prop :=
  (∀ x, legal x → ∃ g, M.Lift x g) ∧
    ∀ t : ψ.Components, ∃ x g, legal x ∧ M.Lift x g ∧ ψ.proj g = t

/-- Equivariant identification on the parameter factor alone. -/
def Realizes {m : ℕ} (ρ : P →* ComplexGL m) {V : Type} [AddCommGroup V] [Module ℂ V]
    (act : P → V → V) : Prop :=
  ∃ b : (Fin m → ℂ) ≃ₗ[ℂ] V, ∀ p x, b ((ρ p).val.mulVec x) = act p (b x)

/-- The representations on all odd-even columns, independently of the
component or root numbers. -/
def Model.Rectangles (rankin : s.Index → s.Index → ∀ {m : ℕ}, (P →* ComplexGL m) → Prop) :
    Prop := ∀ a : Column T, Mixed (M.cell a).1 (M.cell a).2 →
      rankin (M.cell a).1 (M.cell a).2 (T.factor a.1).mu

variable {A₁ : AdditiveData E} (B : SourcePairs A₁ s)

/-- The orthogonal root theorem is needed only for two odd lengths.
The even-even exponent is automatically even. -/
def Orthogonal : Prop := ∀ i j : s.Index, ∀ h : i ≠ j,
  ¬Even (i.val.n : ℕ) → ¬Even (j.val.n : ℕ) →
    (B.pair _ _ (PairFactors.used h)).completed (1/2) = 1

/-- Parameter factors for Arthur's self-dual labels. -/
structure OrdinaryData (s : Blocks (RingEquiv.refl E)) (P : Type p) [Group P] where
  rep : ∀ i : s.Index, P →* ComplexGL i.val.m
  sign : ℂ
  type : sign = 1 ∨ sign = -1
  form : ∀ i, ∃ J : ComplexGL i.val.m,
    J.valᵀ = (sign * (-1)^((i.val.n : ℕ) - 1)) • J.val ∧
      ∀ g, (rep i g).valᵀ * J.val * (rep i g).val = J.val

namespace OrdinaryData
variable {s₀ : Blocks (RingEquiv.refl E)} (U : OrdinaryData s₀ P)

def rankin (i j : s₀.Index) {m : ℕ} (ρ : P →* ComplexGL m) : Prop :=
  Realizes ρ (fun p (X : Matrix (Fin i.val.m) (Fin j.val.m) ℂ) =>
    (U.rep i p).val * X * (U.rep j p).valᵀ)

def Compatible (B : SourcePairs A₁ s₀) (R : RootNumbers T E) : Prop :=
  ∀ i j, Mixed i j → ∀ {m : ℕ} (ρ : P →* ComplexGL m), U.rankin i j ρ →
    SymplecticFactor ρ ∧ ∀ v, R.localValue v ρ = B.factors.value v i.val.label j.val.label

end OrdinaryData

variable {F : Type f} [Field F] [NumberField F] [Algebra F E]

/-- Mok's conjugate-dual blocks with an element in the other coset. -/
structure UnitaryData (d : Unitary.Datum F E) (s : Blocks d.conj.toRingEquiv)
    (P : Type p) [Group P] where
  H : Subgroup P
  index : H.index = 2
  t : P
  outside : t ∉ H
  rep : ∀ i : s.Index, UnitaryPairs.Block H (Fin i.val.m)
  form : ∀ i, ∃ J : ComplexGL i.val.m,
    UnitaryDuality.Conjugate (rep i) (rep i) t J ∧
    J.valᵀ = (d.parity (GlobalGL.degree s.sum) * (-1)^((i.val.n : ℕ) - 1)) •
      (J.val * ((rep i).g (t*t)).val)

namespace UnitaryData
open Langlands.Global.FunctionalEquationComparison
variable {d : Unitary.Datum F E} {s₁ : Blocks d.conj.toRingEquiv} (U : UnitaryData d s₁ P)

def rankin (i j : s₁.Index) {m : ℕ} (ρ : P →* ComplexGL m) : Prop :=
  ∃ δ : ℂ, δ * δ = 1 ∧ Realizes ρ (UnitaryPairs.act (U.rep i) (U.rep j) δ)

/-- A common induction constant for the extension and the additive character,
with the product formula and split normalization. -/
def Compatible (A₀ : AdditiveData F) (B : SourcePairs A₁ s₁) (R : RootNumbers T F) : Prop :=
  d.Traced A₀ A₁ ∧ ∃ l : Place F → ℂ, Function.HasFiniteMulSupport l ∧ (∏ᶠ v, l v) = 1 ∧
    (∀ v, (placesAbove (E := E) v).card = 2 → l v = 1) ∧
    ∀ i j, Mixed i j → ∀ {m : ℕ} (ρ : P →* ComplexGL m), U.rankin i j ρ →
      SymplecticFactor ρ ∧ ∀ v, R.localValue v ρ = l v ^ ((i.val.m : ℕ) * j.val.m) *
        ∏ w ∈ placesAbove v, B.factors.value w i.val.label j.val.label

end UnitaryData
end Langlands.Endoscopy.GlobalPacket.Adjoint
