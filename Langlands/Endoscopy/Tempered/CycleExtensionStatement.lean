import Langlands.BaseChange.CyclicExternalTensorTrace
import Langlands.Endoscopy.Tempered.ExtensionDeterminationStatement

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange
open scoped TensorProduct

universe u v

/-- Linear combinations of product tests paired with the values assigned to
their ordered convolutions on a single factor. -/
def CycleMatch {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (m : ℕ) (Match : SchwartzBruhat G → ℂ → Prop)
    (f : SchwartzBruhat (Fin (m + 1) → G)) (z : ℂ) : Prop :=
  (f, z) ∈ Submodule.span ℂ {p : SchwartzBruhat (Fin (m + 1) → G) × ℂ |
    ∃ ψ : Fin (m + 1) → SchwartzBruhat G,
      p.1 = SchwartzBruhat.piTensor ψ ∧ Match (convolutionProduct μ ψ) p.2}

/-- Rotate a cycle of identical factors and twist the last output. The trace
reduces to a single twisted trace on the convolution in increasing index order. -/
def CycleExtensionStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V)
    (hρ : IsAdmissible ρ) (θ : G ≃* G) (T : Extension θ ρ)
    (m : ℕ) (η : (Fin (m + 1) → G) ≃* (Fin (m + 1) → G)),
    (∀ g i, η g i = if i = Fin.last m then θ (g (finRotate (m + 1) i))
                    else g (finRotate (m + 1) i)) →
    let π := FiniteTensor.external (fun _ : Fin (m + 1) => ρ)
    let hπ := FiniteTensor.isAdmissible_external (fun _ : Fin (m + 1) => ρ) (fun _ => hρ)
    let ν := Measure.pi fun _ : Fin (m + 1) => μ
    ∃ A : Extension η π,
      (∀ x : Fin (m + 1) → V, A (⨂ₜ[ℂ] i, x i) =
        ⨂ₜ[ℂ] i, if i = Fin.last m then T (x (finRotate (m + 1) i))
                  else x (finRotate (m + 1) i)) ∧
      (∀ (ω : Module.Dual ℂ V) (Ω : Module.Dual ℂ (⨂[ℂ] _ : Fin (m + 1), V)),
        (∀ x : Fin (m + 1) → V, Ω (⨂ₜ[ℂ] i, x i) = ∏ i, ω (x i)) →
        ω.comp T.toLinearMap = ω → Ω.comp A.toLinearMap = Ω) ∧
      (∀ ψ : Fin (m + 1) → SchwartzBruhat G,
        twistedDistribution ν π hπ A.toLinearMap (SchwartzBruhat.piTensor ψ) =
        twistedDistribution μ ρ hρ T.toLinearMap (convolutionProduct μ ψ)) ∧
      ∀ Match : SchwartzBruhat G → ℂ → Prop, (∀ f, ∃ z, Match f z) →
        (∀ f z, Match f z → twistedDistribution μ ρ hρ T.toLinearMap f = z) →
        (∀ f, ∃ z, CycleMatch μ m Match f z) ∧
        ∀ f z, CycleMatch μ m Match f z → twistedDistribution ν π hπ A.toLinearMap f = z

end Langlands.Endoscopy.Tempered
