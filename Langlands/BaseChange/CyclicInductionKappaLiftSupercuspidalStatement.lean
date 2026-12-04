import Langlands.BaseChange.KappaLift
import Langlands.ClassFieldTheory.Local.Norms
import Langlands.Representation.Classification.Supercuspidal
import Mathlib.RepresentationTheory.Irreducible

/-!
# Statement: `κ`-lifts of supercuspidal representations with distinct conjugates

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
Proposition 5.5 (printed pp. 152–153), in the case of a trivial stabilizer, for a
nonarchimedean local field `F` of characteristic zero. Let `E/F` be a cyclic extension of
degree `d` with generator `σ₀`, `κ` a continuous character of `F^×` whose kernel is the norm
group of `E`, `b` an `F`-basis of `E` and `e₀ ≠ 0` in `E` with `σ₀ e₀ = (−1)^{m(d−1)} e₀`. Let
`τ` be an irreducible supercuspidal representation of `GL_m(E)` that is isomorphic to none of
its conjugates `τ ∘ σ₀^k`, `0 < k < d`. Then every irreducible admissible representation of
`GL_{md}(F)` that is a `κ`-lift of `τ` (`IsKappaLift`) is supercuspidal. Statement only; not
proved here. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u v uV uW

/-- Henniart–Herb, Proposition 5.5, for a supercuspidal `τ` whose stabilizer in the Galois group
is trivial: every irreducible admissible `κ`-lift `π` of `τ` to `GL_{md}(F)`, with any
intertwiner `A` and constant `c`, is supercuspidal. -/
def CyclicInductionKappaLiftSupercuspidalStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d m : ℕ), IsCyclicAlgebra σ₀ d → 0 < m →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (b : Module.Basis (Fin d) F E) (e₀ : E), e₀ ≠ 0 →
      σ₀ e₀ = (-1) ^ (m * (d - 1)) * e₀ →
    ∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
      (τ : Representation ℂ (GeneralLinear m E) W) (hτ : GeneralLinear.IsSupercuspidal τ),
      τ.IsIrreducible →
      (∀ k : ℕ, 0 < k → k < d → ¬ IsSigmaStable (σ₀ ^ k) m τ) →
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ (GeneralLinear (m * d) F) V) (hπ : IsAdmissible π)
        (A : Module.End ℂ V) (c : ℂ),
        π.IsIrreducible → IsKappaLift b κ σ₀ e₀ τ hτ.1 π hπ A c →
          GeneralLinear.IsSupercuspidal π

end Langlands.BaseChange
