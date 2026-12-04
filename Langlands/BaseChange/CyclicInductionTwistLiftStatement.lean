import Langlands.BaseChange.KappaLift
import Langlands.ClassFieldTheory.Local.Norms
import Langlands.Representation.Twist.Definitions

/-!
# Statement: `κ`-lifts and twists by characters

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
Proposition 4.5 (b) (printed p. 149). Let `E/F` be a finite extension of nonarchimedean local
fields, `b` an `F`-basis of `E`, `κ` a character of `Fˣ`, `σ₀` an automorphism of `E` over `F`
and `e₀ ∈ E`. If `π` is a `κ`-lift of `τ` (`IsKappaLift`) with operator `A` and constant `c`,
then for every continuous character `χ` of `Fˣ` the twist `(χ ∘ det) ⊗ π` is a `κ`-lift of
`(χ ∘ N_{E/F} ∘ det) ⊗ τ`, with the same operator and the same constant. See the paired
Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u v uV uW

/-- Henniart–Herb, Proposition 4.5 (b). If `π` is a `κ`-lift of `τ` with operator `A` and
constant `c`, then for every continuous character `χ : Fˣ → ℂˣ`, `(χ ∘ det) ⊗ π` is a `κ`-lift of
`(χ ∘ N_{E/F} ∘ det) ⊗ τ` with the same operator `A` and the same constant `c`, for all
admissibility proofs of the two twists. -/
def CyclicInductionTwistLiftStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d m : ℕ) (κ : Fˣ →* Circle) (b : Module.Basis (Fin d) F E) (e₀ : E)
    (V : Type uV) [AddCommGroup V] [Module ℂ V] (W : Type uW) [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear m E) W) (hτ : IsAdmissible τ)
    (π : Representation ℂ (GeneralLinear (m * d) F) V) (hπ : IsAdmissible π)
    (A : Module.End ℂ V) (c : ℂ) (χ : Fˣ →* ℂˣ),
    Continuous (fun x : Fˣ => (χ x : ℂ)) →
    let τχ := twist ((χ.comp (LocalClassField.normUnits F E)).comp GeneralLinear.determinant) τ
    let πχ := twist (χ.comp GeneralLinear.determinant) π
    ∀ (hτχ : IsAdmissible τχ) (hπχ : IsAdmissible πχ),
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_t2Space E m
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
      IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c → IsKappaLift b κ σ₀ e₀ τχ hτχ πχ hπχ A c

end Langlands.BaseChange
