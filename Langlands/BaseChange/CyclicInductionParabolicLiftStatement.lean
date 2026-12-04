import Langlands.BaseChange.CyclicInductionInducedIntertwiner
import Langlands.ClassFieldTheory.Local.Norms

/-!
# Statements: `κ`-lifts and normalized parabolic induction

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
§4.6, Proposition (printed p. 150), with the operator and the constant made explicit by
Henniart–Lemaire, *Formules de caractères pour l'induction automorphe* (2010), 3.4–3.7
(printed pp. 56–59). For a cyclic extension `E/F` of degree `d` of nonarchimedean local fields of
characteristic zero and a block shape `B = (m₁, …, m_r)` of `m`, let `π_i` be a `κ`-lift of `τ_i`
with operator `A_i` and constant `c_i`, for the transfer factor defined by `e_i`. Then the normalized
product induction `π = i(π₁, …, π_r)` is a `κ`-lift of `τ = i(τ₁, …, τ_r)`
(`CyclicInductionInducedLiftStatement`, the form given by the proof of the sources), for the
transfer factor defined by `e₀`, with the induced operator
`A(f)(g) = κ(det g) (A₁ ⊗ ⋯ ⊗ A_r)(f(g))` and the constant `κ(h ε)⁻¹ c₁ ⋯ c_r`, where
`e₀ = h e₁ ⋯ e_r` with `h ∈ Fˣ` and `ε = (-1)^{(Σ_{a<b} m_a m_b) d(d-1)/2}`.
`CyclicInductionParabolicLiftStatement` is the form of the sources, which assume `τ` and `π`
irreducible; the module derives it from the first (`cyclicInductionParabolicLift_of_inducedLift`).
See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands GeneralLinear

universe u v uV uW

/-- The sign `ε = (-1)^{(Σ_{a<b} m_a m_b) d(d-1)/2}` of Henniart–Lemaire 3.6 for a block shape
`(m₁, …, m_r)` and a degree `d`, as a unit of `F`. -/
def inductionBlockSign (F : Type u) [Field F] {m : ℕ} (B : BlockShape m) (d : ℕ) : Fˣ :=
  (-1 : Fˣ) ^ ((∑ a : Fin B.length, ∑ b ∈ Finset.Ioi a, B.size a * B.size b) * (d * (d - 1) / 2))

/-- `κ`-lifts and normalized parabolic induction, without irreducibility of the induced
representations (the form of Henniart–Herb 4.6 and Henniart–Lemaire 3.7 given by their proof). Let
`π_a` be an irreducible `κ`-lift of the irreducible `τ_a` for the transfer factor defined by `e_a`,
with operator `A_a` and constant `c_a`, for each block `a` of `B`. Then `i(π₁, …, π_r)` is a
`κ`-lift of `i(τ₁, …, τ_r)` for the transfer factor defined by `e₀ = h e₁ ⋯ e_r`, with the induced
operator `inducedKappaIntertwiner` and the constant `κ(h ε)⁻¹ c₁ ⋯ c_r`,
`ε = inductionBlockSign F B d`. -/
def CyclicInductionInducedLiftStatement : Prop :=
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
      (∀ a, (τ a).IsIrreducible) → (∀ a, (π a).IsIrreducible) →
    ∀ (hlift : ∀ a,
        haveI := LocalFieldTopology.generalLinear_t2Space F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_t2Space E (B.size a)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E (B.size a)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (B.size a)
        IsKappaLift b κ σ₀ (e a) (τ a) (hτ a) (π a) (hπ a) (A a) (c a)),
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      IsKappaLift b κ σ₀ e₀
        ((LocalFieldData.ofInstances E).normalizedProductInduced B τ)
        (isAdmissible_normalizedProductInduced B τ hτ)
        ((LocalFieldData.ofInstances F).normalizedProductInduced
          (scaledBlockShape B d hcyc.pos) π)
        (isAdmissible_normalizedProductInduced (scaledBlockShape B d hcyc.pos) π hπ)
        (inducedKappaIntertwiner (scaledBlockShape B d hcyc.pos) κ hκ π A
          (fun a => (hlift a).2.1))
        (((κ (h * inductionBlockSign F B d) : Circle) : ℂ)⁻¹ * ∏ a, c a)

/-- Henniart–Herb 4.6, Proposition, with Henniart–Lemaire 3.7, Proposition. Let `π_a` be a
`κ`-lift of `τ_a` for the transfer factor defined by `e_a`, with operator `A_a` and constant `c_a`,
for each block `a` of `B`. If `i(τ₁, …, τ_r)` and `i(π₁, …, π_r)` are irreducible, then
`i(π₁, …, π_r)` is a `κ`-lift of `i(τ₁, …, τ_r)` for the transfer factor defined by
`e₀ = h e₁ ⋯ e_r`, with the induced operator `inducedKappaIntertwiner` and the constant
`κ(h ε)⁻¹ c₁ ⋯ c_r`, `ε = inductionBlockSign F B d`. -/
def CyclicInductionParabolicLiftStatement : Prop :=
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
      (∀ a, (τ a).IsIrreducible) → (∀ a, (π a).IsIrreducible) →
    ∀ (hlift : ∀ a,
        haveI := LocalFieldTopology.generalLinear_t2Space F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size a * d)
        haveI := LocalFieldTopology.generalLinear_t2Space E (B.size a)
        haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E (B.size a)
        haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E (B.size a)
        IsKappaLift b κ σ₀ (e a) (τ a) (hτ a) (π a) (hπ a) (A a) (c a)),
      ((LocalFieldData.ofInstances E).normalizedProductInduced B τ).IsIrreducible →
      ((LocalFieldData.ofInstances F).normalizedProductInduced
        (scaledBlockShape B d hcyc.pos) π).IsIrreducible →
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      IsKappaLift b κ σ₀ e₀
        ((LocalFieldData.ofInstances E).normalizedProductInduced B τ)
        (isAdmissible_normalizedProductInduced B τ hτ)
        ((LocalFieldData.ofInstances F).normalizedProductInduced
          (scaledBlockShape B d hcyc.pos) π)
        (isAdmissible_normalizedProductInduced (scaledBlockShape B d hcyc.pos) π hπ)
        (inducedKappaIntertwiner (scaledBlockShape B d hcyc.pos) κ hκ π A
          (fun a => (hlift a).2.1))
        (((κ (h * inductionBlockSign F B d) : Circle) : ℂ)⁻¹ * ∏ a, c a)

/-- The form with irreducible induced representations follows from the form without. -/
theorem cyclicInductionParabolicLift_of_inducedLift
    (h : CyclicInductionInducedLiftStatement.{u, v, uV, uW}) :
    CyclicInductionParabolicLiftStatement.{u, v, uV, uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hpar₀ B e he hpar h₀ hh W _ _
    τ hτ V _ _ π hπ A c hτirr hπirr hlift _ _
  exact h F E σ₀ d m hcyc hm κ hκ hker b e₀ he₀ hpar₀ B e he hpar h₀ hh W τ hτ V π hπ A c hτirr
    hπirr hlift

end Langlands.BaseChange
