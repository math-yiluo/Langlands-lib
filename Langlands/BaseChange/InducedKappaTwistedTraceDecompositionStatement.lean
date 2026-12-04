import Langlands.BaseChange.CyclicInductionInducedIntertwiner

/-!
# Statement: the induced `κ`-twisted trace as a combination of irreducible twisted traces

Let `F` be a nonarchimedean local field, `κ` a continuous character of `Fˣ`, `B = (n₁, …, n_r)` a
block shape of `n > 0`, and `π_a` irreducible admissible representations of `GL_{n_a}(F)` with
`κ`-intertwiners `A_a` (`IsKappaIntertwiner`). For the normalized product induction
`π = i(π₁, …, π_r)` and its induced operator `A` (`inducedKappaIntertwiner`), the twisted
distribution `φ ↦ tr(π(φ) ∘ A)` is a linear combination, with coefficients not all zero, of the
twisted distributions of finitely many pairwise inequivalent irreducible admissible
representations of `GL_n(F)` with `κ`-intertwiners. The nonzero coefficient comes from the
constituent of Zelevinsky (1980), Proposition 8.4, which occurs with multiplicity one. This
module states the proposition and does not prove it. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands GeneralLinear

universe u uV

/-- For irreducible admissible representations `π_a` of the blocks `GL_{n_a}(F)` of a shape `B`
of `n > 0`, with `κ`-intertwiners `A_a`, there are finitely many pairwise inequivalent
irreducible admissible representations `ρ_i` of `GL_n(F)` on spaces in `Type (max u uV)`, with
`κ`-intertwiners `A'_i`, and complex numbers `c_i`, not all zero, such that for every Haar
measure on `GL_n(F)` the twisted distribution `φ ↦ tr(i(π)(φ) ∘ A)` of the normalized product
induction `i(π) = i(π₁, …, π_r)` with its induced operator `A` is
`φ ↦ ∑ᵢ cᵢ tr(ρᵢ(φ) ∘ A'ᵢ)`. -/
def InducedKappaTwistedTraceDecompositionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (n : ℕ), 0 < n → ∀ (B : BlockShape n) (κ : Fˣ →* Circle) (hκ : Continuous κ)
    (V : Fin B.length → Type uV) [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    (π : ∀ a, Representation ℂ (GeneralLinear (B.size a) F) (V a))
    (hπ : ∀ a, IsAdmissible (π a)) (A : ∀ a, Module.End ℂ (V a))
    (hA : ∀ a, IsKappaIntertwiner κ (π a) (A a)),
    (∀ a, (π a).IsIrreducible) →
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    ∃ (k : ℕ) (W : Fin k → Type (max u uV)) (_ : ∀ i, AddCommGroup (W i))
      (_ : ∀ i, Module ℂ (W i)) (ρ : ∀ i, Representation ℂ (GeneralLinear n F) (W i))
      (hρ : ∀ i, IsAdmissible (ρ i)) (A' : ∀ i, Module.End ℂ (W i)) (c : Fin k → ℂ),
      (∀ i, (ρ i).IsIrreducible) ∧ (∀ i, IsKappaIntertwiner κ (ρ i) (A' i)) ∧
      Pairwise (fun i j => ¬ Nonempty ((ρ i).Equiv (ρ j))) ∧ (∃ i, c i ≠ 0) ∧
      letI : MeasurableSpace (GeneralLinear n F) := borel _
      haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
      ∀ (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure]
        (φ : SchwartzBruhat (GeneralLinear n F)),
        twistedDistribution μG ((LocalFieldData.ofInstances F).normalizedProductInduced B π)
            (isAdmissible_normalizedProductInduced B π hπ)
            (inducedKappaIntertwiner B κ hκ π A hA) φ =
          ∑ i, c i * twistedDistribution μG (ρ i) (hρ i) (A' i) φ

end Langlands.BaseChange
