import Langlands.Endoscopy.Tempered.ExtensionDeterminationStatement
import Langlands.BaseChange.ExternalTensorTwistedCharacter

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange
open scoped TensorProduct

universe b m j v

/-- Determine the paired extension on a finite product from the defining transfer
identity on product tests and the separate factor identities. The residual slot
`r` carries the packet sum. `Match i f t` records the value `t` of a matching
endoscopic test. The second conclusion evaluates a decomposable functional. -/
def BlockExtensionStatement : Prop :=
  ∀ {ι : Type b} [Fintype ι] [DecidableEq ι] (r : ι)
    {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
    [∀ i, TotallyDisconnectedSpace (H i)] [∀ i, MeasurableSpace (H i)]
    [∀ i, BorelSpace (H i)] (μ : ∀ i, Measure (H i)) [∀ i, (μ i).IsHaarMeasure]
    (θ : ∀ i, H i ≃* H i) (η : (∀ i, H i) ≃* (∀ i, H i)),
    (∀ g i, η g i = θ i (g i)) → Continuous η →
    (∃ n : ℕ, 0 < n ∧ ∀ g, (⇑η)^[n] g = g) →
    ∀ {J : Type j} [Fintype J] {V : J → ι → Type v}
    [∀ a i, AddCommGroup (V a i)] [∀ a i, Module ℂ (V a i)]
    (π : ∀ a i, Representation ℂ (H i) (V a i))
    (ha : ∀ a i, IsAdmissible (π a i)), (∀ a i, (π a i).IsIrreducible) →
    (Pairwise fun a d => ¬ Nonempty ((FiniteTensor.external (π a)).Equiv
      (FiniteTensor.external (π d)))) →
    ∀ (c : J → ℂ) (p : J → ℂˣ)
    (A : ∀ a, Extension η (FiniteTensor.external (π a)))
    (B : ∀ a i, Extension (θ i) (π a i))
    (Match : ∀ i, SchwartzBruhat (H i) → ℂ → Prop),
    (∀ i f, ∃ t, Match i f t) →
    (∀ (f : ∀ i, SchwartzBruhat (H i)) (t : ι → ℂ), (∀ i, Match i (f i) (t i)) →
      extensionCharacter (Measure.pi μ) (fun a => FiniteTensor.external (π a))
        (fun a => FiniteTensor.isAdmissible_external (π a) (ha a)) c A
          (SchwartzBruhat.piTensor f) = ∏ i, t i) →
    (∀ f t, Match r f t →
      ∑ a, c a * (p a : ℂ) * twistedDistribution (μ r) (π a r) (ha a r)
        (B a r).toLinearMap f = t) →
    (∀ i, i ≠ r → ∀ a f t, Match i f t →
      twistedDistribution (μ i) (π a i) (ha a i) (B a i).toLinearMap f = t) →
    ∀ a, c a ≠ 0 →
      (A a).toLinearMap = (p a : ℂ) • PiTensorProduct.map (fun i => (B a i).toLinearMap) ∧
      ∀ (ω : ∀ i, Module.Dual ℂ (V a i)) (Ω : Module.Dual ℂ (⨂[ℂ] i, V a i)),
        (∀ x : ∀ i, V a i, Ω (⨂ₜ[ℂ] i, x i) = ∏ i, ω i (x i)) →
        (∀ i x, ω i (B a i x) = ω i x) → ∀ x, Ω (A a x) = (p a : ℂ) * Ω x

end Langlands.Endoscopy.Tempered
