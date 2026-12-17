import Langlands.Endoscopy.Tempered.ExtensionDeterminationStatement
import Langlands.Endoscopy.GenericIntertwining.Models
import Langlands.Representation.Whittaker.Algebraic
import Langlands.BaseChange.ExternalTensorTwistedCharacter
import Langlands.BaseChange.TwistedLocalGroupTransport

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange GenericIntertwining Whittaker
open scoped TensorProduct

universe g b m j v x

/-- The paired map in the `Lift.act` convention. The twisted traces are taken
on the actual Levi, before passing to product coordinates. -/
def LeviNormalizationStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] (P : Parabolic G) (w : Lift P P)
    [LocallyCompactSpace P.M] [TotallyDisconnectedSpace P.M]
    [MeasurableSpace P.M] [BorelSpace P.M] (ν : Measure P.M) [ν.IsHaarMeasure]
    {ι : Type b} [Fintype ι] [DecidableEq ι] (r : ι)
    {H : ι → Type m} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)]
    [∀ i, TotallyDisconnectedSpace (H i)] [∀ i, MeasurableSpace (H i)]
    [∀ i, BorelSpace (H i)] (μ : ∀ i, Measure (H i)) [∀ i, (μ i).IsHaarMeasure]
    (α : P.M ≃ₜ* (∀ i, H i)) (θ : ∀ i, H i ≃* H i),
    ν.map α = Measure.pi μ →
    (∀ h i, α (w.levi h) i = θ i (α h i)) →
    (∃ n : ℕ, 0 < n ∧ ∀ h, (⇑w.levi)^[n] h = h) →
    ∀ {J : Type j} [Fintype J] {X : J → Type x} [∀ a, AddCommGroup (X a)]
      [∀ a, Module ℂ (X a)] (π : ∀ a, Representation ℂ P.M (X a))
      (hπ : ∀ a, IsAdmissible (π a)) (A : ∀ a, (w.act (π a)).Equiv (π a))
      {V : J → ι → Type v} [∀ a i, AddCommGroup (V a i)] [∀ a i, Module ℂ (V a i)]
      (ρ : ∀ a i, Representation ℂ (H i) (V a i)) (ha : ∀ a i, IsAdmissible (ρ a i))
      (e : ∀ a, (π a).Equiv ((FiniteTensor.external (ρ a)).comp α.toMonoidHom)),
      (∀ a i, (ρ a i).IsIrreducible) →
      (Pairwise fun a d => ¬ Nonempty ((FiniteTensor.external (ρ a)).Equiv
        (FiniteTensor.external (ρ d)))) →
    ∀ (c : J → ℂ) (p : J → ℂˣ) (B : ∀ a i, Extension (θ i) (ρ a i))
      (Match : ∀ i, SchwartzBruhat (H i) → ℂ → Prop),
      (∀ i f, ∃ z, Match i f z) →
      (∀ (f : ∀ i, SchwartzBruhat (H i)) (z : ι → ℂ), (∀ i, Match i (f i) (z i)) →
        ∑ a, c a * twistedDistribution ν (π a) (hπ a) (A a).toLinearMap
          (Hecke.TestFunction.pullback α.toHomeomorph (SchwartzBruhat.piTensor f)) =
            ∏ i, z i) →
      (∀ f z, Match r f z → ∑ a, c a * (p a : ℂ) *
        twistedDistribution (μ r) (ρ a r) (ha a r) (B a r).toLinearMap f = z) →
      (∀ i, i ≠ r → ∀ a f z, Match i f z →
        twistedDistribution (μ i) (ρ a i) (ha a i) (B a i).toLinearMap f = z) →
    ∀ a, c a ≠ 0 →
      (∀ y, e a (A a y) =
        (p a : ℂ) • PiTensorProduct.map (fun i => (B a i).toLinearMap) (e a y)) ∧
      ∀ (U : Subgroup P.M) (χ : U →* ℂˣ) (N : ∀ i, Subgroup (H i))
        (ψ : ∀ i, N i →* ℂˣ) (axis : ∀ i, N i →* U),
        (∀ i h, α (axis i h) = Pi.mulSingle i (h : H i)) →
        (∀ i h, χ (axis i h) = ψ i h) →
        (Nontrivial (functionals U χ (π a)) →
          ∀ i, Nontrivial (functionals (N i) (ψ i) (ρ a i))) ∧
        ((∀ i (ℓ : functionals (N i) (ψ i) (ρ a i)),
          ℓ.val.comp ((if i = r then (p a : ℂ) else 1) • (B a i).toLinearMap) = ℓ.val) →
          ∀ ω : functionals U χ (π a), ω.val.comp (A a).toLinearMap = ω.val)

end Langlands.Endoscopy.Tempered
