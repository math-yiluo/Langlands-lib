import Langlands.BaseChange.CyclicInductionInducedIntertwiner

/-!
# Statement: nonvanishing of induced `κ`-twisted characters on the regular set

Let `F` be a nonarchimedean local field of characteristic zero, `κ` a continuous character of `Fˣ`,
`B = (n₁, …, n_r)` a block shape of `n > 0`, and `π_a` irreducible admissible representations of
`GL_{n_a}(F)` with `κ`-intertwiners `A_a` (`IsKappaIntertwiner`). For the normalized product
induction `π = i(π₁, …, π_r)` and its induced operator `A` (`inducedKappaIntertwiner`), the twisted
distribution `φ ↦ tr(π(φ) ∘ A)` does not vanish on the Schwartz–Bruhat functions supported in the
regular semisimple set. This is the nonvanishing that Henniart–Lemaire (2010), 4.10, use for a
`κ`-lift of a generic unitary component; Henniart–Herb 3.9–3.11 describe the twisted character on
the regular set. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands GeneralLinear

universe u uV

/-- For irreducible admissible representations `π_a` of the blocks `GL_{n_a}(F)` of a shape `B` of
`n > 0`, with `κ`-intertwiners `A_a`, and every Haar measure on `GL_n(F)`, some Schwartz–Bruhat
function `φ` supported in the regular semisimple set has
`tr(i(π)(φ) ∘ A) ≠ 0`, where `i(π) = i(π₁, …, π_r)` and `A` is the induced operator
`A(f)(g) = κ(det g) (A₁ ⊗ ⋯ ⊗ A_r)(f(g))`. -/
def InducedKappaTwistedCharacterNonvanishingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (n : ℕ), 0 < n → ∀ (B : BlockShape n) (κ : Fˣ →* Circle) (hκ : Continuous κ)
    (V : Fin B.length → Type uV) [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    (π : ∀ a, Representation ℂ (GeneralLinear (B.size a) F) (V a))
    (hπ : ∀ a, IsAdmissible (π a)) (A : ∀ a, Module.End ℂ (V a))
    (hA : ∀ a, IsKappaIntertwiner κ (π a) (A a)),
    (∀ a, (π a).IsIrreducible) →
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    ∀ (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure],
      ∃ φ : SchwartzBruhat (GeneralLinear n F), IsRegularSupported (φ : GeneralLinear n F → ℂ) ∧
        twistedDistribution μG ((LocalFieldData.ofInstances F).normalizedProductInduced B π)
          (isAdmissible_normalizedProductInduced B π hπ)
          (inducedKappaIntertwiner B κ hκ π A hA) φ ≠ 0

end Langlands.BaseChange
