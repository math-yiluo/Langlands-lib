import Langlands.BaseChange.CyclicInductionParabolicLiftStatement
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.Representation.Shahidi.Induction
import Langlands.Representation.Whittaker.GeneralLinear

/-!
# Statement: `κ`-lifts of Galois-regular generic representations

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
Theorem 5.6 (printed p. 153), with §2.4 (printed p. 137) for Galois regularity. Let `E/F` be a
cyclic extension of degree `d` of nonarchimedean local fields of characteristic zero, with generator
`σ₀`, and `κ` a continuous character of `Fˣ` whose kernel is the norm group. Let
`τ₁, …, τ_r` be irreducible essentially square-integrable representations of the blocks
`GL_{m_i}(E)` of a block shape of `m`, with `κ`-lifts `π_i`.

* `IsGaloisRegularFamily σ₀ d B τ`: for distinct blocks `a ≠ b` and every `k < d`, the normalized
  product `τ_a × (τ_b ∘ σ₀^k)` is irreducible. For essentially square-integrable blocks this
  says that no segment of one block is linked to a Galois conjugate of the segment of another
  (Zelevinsky, Theorem 9.7), which is Galois regularity in the sense of HH 2.4.
* `CyclicInductionGaloisRegularIrreducibilityStatement`: under Galois regularity, the normalized
  product `π₁ × ⋯ × π_r` is irreducible and generic (the argument of the proof of HH 5.6).
* `CyclicInductionGaloisRegularLiftStatement` (HH 5.6): if moreover `τ₁ × ⋯ × τ_r` is irreducible,
  then `π₁ × ⋯ × π_r` is irreducible, generic and a `κ`-lift of it, with the operator and the
  constant of `CyclicInductionParabolicLiftStatement`.

See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands GeneralLinear

universe u v uV uW

/-- Galois regularity of a family of representations of the blocks of a shape `B` of `GL_m(E)`
(Henniart–Herb 2.4, through Zelevinsky's Theorem 9.7): for distinct blocks `a ≠ b` and every
`k < d`, the normalized product of `τ_a` and of the conjugate `g ↦ τ_b(σ₀^k(g))` of `τ_b`, induced
from the standard parabolic of type `(m_a, m_b)`, is irreducible. -/
def IsGaloisRegularFamily {F : Type u} [Field F] {E : Type v} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E]
    (σ₀ : E ≃ₐ[F] E) (d : ℕ) {m : ℕ} (B : BlockShape m)
    {W : Fin B.length → Type uW} [∀ a, AddCommGroup (W a)] [∀ a, Module ℂ (W a)]
    (τ : ∀ a, Representation ℂ (GeneralLinear (B.size a) E) (W a)) : Prop :=
  ∀ a b : Fin B.length, a ≠ b → ∀ k : ℕ, k < d →
    ((LocalFieldData.ofInstances E).normalizedProductInduced
      (Shahidi.twoBlocks (B.size a) (B.size b) (B.positive a) (B.positive b))
      (Shahidi.pairFamily (τ a)
        ((τ b).comp (entrywiseAut (σ₀ ^ k) (B.size b)).toMonoidHom))).IsIrreducible

/-- The irreducibility step of the proof of Henniart–Herb, Theorem 5.6. Let `τ_a` be irreducible
essentially square-integrable representations of the blocks `GL_{m_a}(E)` of a shape `B` of `m`,
forming a Galois-regular family, and let `π_a` be irreducible admissible `κ`-lifts of `τ_a`, for
transfer factors defined by elements `e_a` with `σ₀ e_a = (-1)^{m_a(d-1)} e_a`. Then the normalized
product `π₁ × ⋯ × π_r` of `GL_{md}(F)` is irreducible and generic. -/
def CyclicInductionGaloisRegularIrreducibilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d m : ℕ) (hcyc : IsCyclicAlgebra σ₀ d), 0 < m →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (B : BlockShape m) (e : Fin B.length → E),
      (∀ a, e a ≠ 0) → (∀ a, σ₀ (e a) = (-1) ^ (B.size a * (d - 1)) * e a) →
    ∀ (W : Fin B.length → Type uW) [∀ a, AddCommGroup (W a)] [∀ a, Module ℂ (W a)]
      (τ : ∀ a, Representation ℂ (GeneralLinear (B.size a) E) (W a))
      (hτ : ∀ a, IsAdmissible (τ a))
      (V : Fin B.length → Type uV) [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
      (π : ∀ a, Representation ℂ (GeneralLinear (B.size a * d) F) (V a))
      (hπ : ∀ a, IsAdmissible (π a))
      (A : ∀ a, Module.End ℂ (V a)) (c : Fin B.length → ℂ),
      (∀ a, (τ a).IsIrreducible ∧ IsEssentiallySquareIntegrable (τ a)) →
      (∀ a, (π a).IsIrreducible) →
      (∀ a,
        haveI := LocalFieldTopology.generalLinear_t2Space F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_t2Space E (B.size a)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E (B.size a)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (B.size a)
        IsKappaLift b κ σ₀ (e a) (τ a) (hτ a) (π a) (hπ a) (A a) (c a)) →
      IsGaloisRegularFamily σ₀ d B τ →
      ((LocalFieldData.ofInstances F).normalizedProductInduced
          (scaledBlockShape B d hcyc.pos) π).IsIrreducible ∧
        ∃ (r : ℕ) (hr : r + 1 = m * d) (ψ : UnitaryAdditiveCharacter F),
          Whittaker.IsGeneric ψ r
            (((LocalFieldData.ofInstances F).normalizedProductInduced
              (scaledBlockShape B d hcyc.pos) π).comp
                (GeneralLinear.reindex (R := F) (finCongr hr)).toMonoidHom)

/-- Henniart–Herb, Theorem 5.6. Let `τ_a` be irreducible essentially square-integrable
representations of the blocks of a shape `B` of `m`, forming a Galois-regular family whose
normalized product `τ = τ₁ × ⋯ × τ_r` is irreducible, and let `π_a` be irreducible admissible
`κ`-lifts of `τ_a`, with operators `A_a` and constants `c_a`, for transfer factors defined by
elements `e_a` with `σ₀ e_a = (-1)^{m_a(d-1)} e_a`. Let `e₀ = h e₁ ⋯ e_r` with `h ∈ Fˣ`. Then
`π = π₁ × ⋯ × π_r` is irreducible and generic, and is a `κ`-lift of `τ` for the transfer factor
defined by `e₀`, with the operator `inducedKappaIntertwiner` and the constant
`κ(h ε)⁻¹ c₁ ⋯ c_r`, `ε = inductionBlockSign F B d`. -/
def CyclicInductionGaloisRegularLiftStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d m : ℕ) (hcyc : IsCyclicAlgebra σ₀ d), 0 < m →
    ∀ (κ : Fˣ →* Circle) (hκ : Continuous κ), κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 → σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (B : BlockShape m) (e : Fin B.length → E),
      (∀ a, e a ≠ 0) → (∀ a, σ₀ (e a) = (-1) ^ (B.size a * (d - 1)) * e a) →
    ∀ (h : Fˣ), algebraMap F E (h : F) * ∏ a, e a = e₀ →
    ∀ (W : Fin B.length → Type uW) [∀ a, AddCommGroup (W a)] [∀ a, Module ℂ (W a)]
      (τ : ∀ a, Representation ℂ (GeneralLinear (B.size a) E) (W a))
      (hτ : ∀ a, IsAdmissible (τ a))
      (V : Fin B.length → Type uV) [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
      (π : ∀ a, Representation ℂ (GeneralLinear (B.size a * d) F) (V a))
      (hπ : ∀ a, IsAdmissible (π a))
      (A : ∀ a, Module.End ℂ (V a)) (c : Fin B.length → ℂ),
      (∀ a, (τ a).IsIrreducible ∧ IsEssentiallySquareIntegrable (τ a)) →
      (∀ a, (π a).IsIrreducible) →
    ∀ (hlift : ∀ a,
        haveI := LocalFieldTopology.generalLinear_t2Space F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_t2Space E (B.size a)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E (B.size a)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (B.size a)
        IsKappaLift b κ σ₀ (e a) (τ a) (hτ a) (π a) (hπ a) (A a) (c a)),
      ((LocalFieldData.ofInstances E).normalizedProductInduced B τ).IsIrreducible →
      IsGaloisRegularFamily σ₀ d B τ →
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      ((LocalFieldData.ofInstances F).normalizedProductInduced
          (scaledBlockShape B d hcyc.pos) π).IsIrreducible ∧
        (∃ (r : ℕ) (hr : r + 1 = m * d) (ψ : UnitaryAdditiveCharacter F),
          Whittaker.IsGeneric ψ r
            (((LocalFieldData.ofInstances F).normalizedProductInduced
              (scaledBlockShape B d hcyc.pos) π).comp
                (GeneralLinear.reindex (R := F) (finCongr hr)).toMonoidHom)) ∧
        IsKappaLift b κ σ₀ e₀
          ((LocalFieldData.ofInstances E).normalizedProductInduced B τ)
          (isAdmissible_normalizedProductInduced B τ hτ)
          ((LocalFieldData.ofInstances F).normalizedProductInduced
            (scaledBlockShape B d hcyc.pos) π)
          (isAdmissible_normalizedProductInduced (scaledBlockShape B d hcyc.pos) π hπ)
          (inducedKappaIntertwiner (scaledBlockShape B d hcyc.pos) κ hκ π A
            (fun a => (hlift a).2.1))
          (((κ (h * inductionBlockSign F B d) : Circle) : ℂ)⁻¹ * ∏ a, c a)

end Langlands.BaseChange
