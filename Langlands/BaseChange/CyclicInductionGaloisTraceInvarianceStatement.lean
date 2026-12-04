import Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftStatement

/-!
# Statement: traces of Galois conjugates agree on matching tests

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
§4.4, Remark 2 (printed p. 149), and the end of §8.11 (printed p. 178), for a nonarchimedean
local field `F` of characteristic zero. Let `E/F` be a cyclic extension of degree `d` with
generator `σ₀` and `κ`, `b`, `e₀` the transfer data of `CyclicInductionDiscreteSeriesLiftStatement`.
If a Schwartz–Bruhat function `f` on `GL_m(E)`, supported in the elements regular semisimple in
`GL_{md}(F)`, has `κ`-matching orbital integrals with some function on `GL_{md}(F)`, then every
irreducible admissible representation `τ` of `GL_m(E)` and each of its conjugates
`τ ∘ GL_m(σ₀^j)` have the same trace at `f`. This module states the proposition and does not
prove it. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u v uW

/-- Henniart–Herb, §4.4, Remark 2, and the end of §8.11. Let `f` be a Schwartz–Bruhat function
on `GL_m(E)` supported in the elements regular semisimple in `GL_{md}(F)` that matches
(`AreKappaMatching`) some function `φ` on `GL_{md}(F)` for Haar measures `μG` and `μH`. Then
for every irreducible admissible representation `τ` of `GL_m(E)` and every `j`, the
representation `τ ∘ GL_m(σ₀^j)`, obtained by applying `σ₀^j` to the matrix entries, has the
same trace at `f` as `τ` for `μH`. -/
def CyclicInductionGaloisTraceInvarianceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d m : ℕ), IsCyclicAlgebra σ₀ d → 0 < m →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear m E) W),
      τ.IsIrreducible → ∀ hτ : IsAdmissible τ,
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      letI : MeasurableSpace (GeneralLinear (m * d) F) := borel _
      haveI : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
      letI : MeasurableSpace (GeneralLinear m E) := borel _
      haveI : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
      ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
        (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
        (φ : GeneralLinear (m * d) F → ℂ) (f : SchwartzBruhat (GeneralLinear m E)),
        (∀ h : GeneralLinear m E, f h ≠ 0 →
          IsRegularSemisimple (restrictionEmbedding b m h)) →
        AreKappaMatching b κ σ₀ e₀ μG μH φ f →
        ∀ (j : ℕ) (hτj : IsAdmissible
            (τ.comp (Matrix.GeneralLinearGroup.map ((σ₀ ^ j : E ≃ₐ[F] E) : E →+* E)))),
          Character.distribution μH
              (τ.comp (Matrix.GeneralLinearGroup.map ((σ₀ ^ j : E ≃ₐ[F] E) : E →+* E))) hτj f =
            Character.distribution μH τ hτ f

end Langlands.BaseChange
