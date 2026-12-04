import Langlands.AllField.Representation.Induction.BlockFactors
import Langlands.BaseChange.PseudoCoefficient
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.Representation.Shahidi.Induction
import Langlands.Representation.Twist.RealPower
import Langlands.Representation.Unitary.Basic
import Langlands.Representation.Whittaker.GeneralLinear

/-!
# Statements: generic unitary representations of `GL_n` over a nonarchimedean local field

Three statements of the classification of Bernstein, Tadić and Zelevinsky, for a nonarchimedean
local field `K` of characteristic zero given by instances (`IsNonarchimedeanLocalField`), with
representations on complex vector spaces and normalized parabolic induction
`LocalFieldData.normalizedProductInduced` from standard upper block parabolic subgroups:

* `LocalFieldUnitaryGenericExhaustionStatement`: every unitarizable generic representation of
  `GL_n(K)`, `n > 0`, is isomorphic to `η₁ν^{s₁} × ⋯ × η_rν^{s_r}` with `η_a` irreducible
  square-integrable, `|s_a| < 1/2`, and the family `(η_a, s_a)` stable under
  `(η, s) ↦ (η, -s)` (Tadić, Theorem D; Zelevinsky, Theorem 9.7; Henniart–Herb 2.3, Lemma).
* `LocalFieldSquareIntegrablePairIrreducibilityStatement`: for irreducible square-integrable
  `η`, `η'` and real `s`, `s'` with `|s - s'| < 1`, the product `ην^s × η'ν^{s'}` is irreducible
  (Zelevinsky, Theorem 9.7 (a): the segments are not linked).
* `LocalFieldTemperedHermitianProductUnitarityStatement`: for irreducible tempered `π_a` and a
  family `(π_a, s_a)` stable under `(π, s) ↦ (π, -s)` with `|s_a| < 1/2`, the product
  `π₁ν^{s₁} × ⋯ × π_rν^{s_r}` is unitarizable (Tadić, Theorem D (i)).

`ν = |det|` is `JacquetLanglands.determinantNorm`, and `ν^s` twists are
`realPowerTwist (determinantNorm K n) s`. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Classification

open Langlands.GeneralLinear Langlands.JacquetLanglands HarmonicAnalysis

universe u uV uW uX

/-- A family `(π_a, s_a)` indexed by the blocks of `B` is stable under `(π, s) ↦ (π, -s)`: there is
a permutation `e` of the blocks with `s_{e a} = -s_a` and `π_{e a}` isomorphic to `π_a`, after the
identification of `GL_{n_{e a}}` with `GL_{n_a}` along the equality of block sizes. -/
def HasHermitianSymmetricExponents {K : Type u} [Field K] {n : ℕ} (B : BlockShape n)
    {V : Fin B.length → Type uV} [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    (π : ∀ a, Representation ℂ (GeneralLinear (B.size a) K) (V a)) (s : Fin B.length → ℝ) :
    Prop :=
  ∃ e : Equiv.Perm (Fin B.length), ∀ a, s (e a) = -s a ∧
    ∃ h : B.size a = B.size (e a),
      Nonempty (Representation.Equiv
        ((π (e a)).comp (GeneralLinear.reindex (R := K) (finCongr h)).toMonoidHom) (π a))

/-- Exhaustion in the classification of generic unitary representations (Tadić, Theorem D, with
Zelevinsky, Theorem 9.7; Henniart–Herb 2.3, Lemma). Every unitarizable representation of
`GL_n(K)`, `n > 0`, that is generic for some nontrivial continuous unitary additive character is
isomorphic to a normalized product `η₁ν^{s₁} × ⋯ × η_rν^{s_r}` with irreducible square-integrable
`η_a`, `|s_a| < 1/2` and `(η_a, s_a)` stable under `(η, s) ↦ (η, -s)`. -/
def LocalFieldUnitaryGenericExhaustionStatement : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (n : ℕ) (W : Type uW) [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear n K) W),
    IsUnitarizable τ →
    (∃ (r : ℕ) (hr : r + 1 = n) (ψ : UnitaryAdditiveCharacter K),
      Whittaker.IsGeneric ψ r (τ.comp (GeneralLinear.reindex (R := K) (finCongr hr)).toMonoidHom)) →
    ∃ (B : BlockShape n) (X : Fin B.length → Type (max u uW))
      (_ : ∀ a, AddCommGroup (X a)) (_ : ∀ a, Module ℂ (X a))
      (η : ∀ a, Representation ℂ (GeneralLinear (B.size a) K) (X a)) (s : Fin B.length → ℝ),
      (∀ a, (η a).IsIrreducible ∧ IsSquareIntegrable (η a)) ∧
      (∀ a, |s a| < 1 / 2) ∧
      HasHermitianSymmetricExponents B η s ∧
      Nonempty (Representation.Equiv τ ((LocalFieldData.ofInstances K).normalizedProductInduced B
        (fun a => realPowerTwist (determinantNorm K (B.size a)) (s a) (η a))))

/-- Irreducibility of the product of two twisted square-integrable representations whose
exponents differ by less than `1` (Zelevinsky, Theorem 9.7 (a)): for irreducible square-integrable
`η` of `GL_n(K)` and `η'` of `GL_{n'}(K)` and `|s - s'| < 1`, the normalized induction of
`ην^s ⊗ η'ν^{s'}` from the standard parabolic subgroup of type `(n, n')` is irreducible. -/
def LocalFieldSquareIntegrablePairIrreducibilityStatement : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (X X' : Type uX) [AddCommGroup X] [Module ℂ X] [AddCommGroup X'] [Module ℂ X']
    (η : Representation ℂ (GeneralLinear n K) X)
    (η' : Representation ℂ (GeneralLinear n' K) X') (s s' : ℝ),
    η.IsIrreducible → IsSquareIntegrable η →
    η'.IsIrreducible → IsSquareIntegrable η' →
    |s - s'| < 1 →
    ((LocalFieldData.ofInstances K).normalizedProductInduced (Shahidi.twoBlocks n n' hn hn')
      (Shahidi.pairFamily (realPowerTwist (determinantNorm K n) s η)
        (realPowerTwist (determinantNorm K n') s' η'))).IsIrreducible

/-- Unitarity of the products of complementary-series type built from tempered representations
(Tadić, Theorem D (i), with the description of tempered representations as products of
square-integrable ones): for irreducible tempered `π_a` and a family `(π_a, s_a)` stable under
`(π, s) ↦ (π, -s)` with `|s_a| < 1/2`, the normalized product `π₁ν^{s₁} × ⋯ × π_rν^{s_r}` is
unitarizable. -/
def LocalFieldTemperedHermitianProductUnitarityStatement : Prop :=
  ∀ (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K]
    (n : ℕ) (B : BlockShape n)
    (V : Fin B.length → Type uV) [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    (π : ∀ a, Representation ℂ (GeneralLinear (B.size a) K) (V a)) (s : Fin B.length → ℝ),
    (∀ a, (π a).IsIrreducible ∧ BaseChange.IsTemperedRep (π a)) →
    (∀ a, |s a| < 1 / 2) →
    HasHermitianSymmetricExponents B π s →
    IsUnitarizable ((LocalFieldData.ofInstances K).normalizedProductInduced B
      (fun a => realPowerTwist (determinantNorm K (B.size a)) (s a) (π a)))

/-- The three statements together, at the universe levels of the field, of the generic unitary
representations, of the pairs of square-integrable representations and of the tempered
blocks. -/
def LocalFieldUnitaryGenericClassificationStatements : Prop :=
  LocalFieldUnitaryGenericExhaustionStatement.{u, uW} ∧
    LocalFieldSquareIntegrablePairIrreducibilityStatement.{u, uX} ∧
    LocalFieldTemperedHermitianProductUnitarityStatement.{u, uV}

end Langlands.Classification
