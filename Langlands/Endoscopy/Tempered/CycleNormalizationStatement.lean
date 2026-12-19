import Langlands.Endoscopy.Tempered.CycleExtensionStatement
import Langlands.Endoscopy.GLTwist
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.Representation.Whittaker.Algebraic

noncomputable section

namespace Langlands.Endoscopy.Tempered

open MeasureTheory HarmonicAnalysis BaseChange Whittaker

universe l e g v x

/-- On a positive cycle use the identity on one GL block. On a negative
cycle use the pinned conjugate inverse transpose. -/
def cycleTwist {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ) (t : ZMod 2) :
    GeneralLinear n E ≃* GeneralLinear n E :=
  if t = 0 then MulEquiv.refl _ else glTwist σ n hσ

/-- A realization of one factor of the Levi in cycle coordinates, including
the single-block spectral input and the transport of tests and subgroup axes. -/
def IsGLCycle {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n m : ℕ) (t : ZMod 2)
    {H : Type g} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    (ν : Measure H) (η : H ≃* H) (N : Subgroup H) (ψ : N →* ℂˣ)
    {X : Type x} [AddCommGroup X] [Module ℂ X] (π : Representation ℂ H X)
    (Match : SchwartzBruhat H → ℂ → Prop) : Prop :=
  ∃ (_ : LocallyCompactSpace (GeneralLinear n E)) (_ : TotallyDisconnectedSpace (GeneralLinear n E))
    (_ : SecondCountableTopology (GeneralLinear n E)) (_ : MeasurableSpace (GeneralLinear n E))
    (_ : BorelSpace (GeneralLinear n E)) (μ : Measure (GeneralLinear n E)) (_ : μ.IsHaarMeasure)
    (α : H ≃ₜ* (Fin (m + 1) → GeneralLinear n E))
    (V : Type v) (_ : AddCommGroup V) (_ : Module ℂ V)
    (ρ : Representation ℂ (GeneralLinear n E) V) (ha : IsAdmissible ρ)
    (T : Extension (cycleTwist σ hσ n t) ρ)
    (U : Subgroup (GeneralLinear n E)) (χ : U →* ℂˣ) (ω : functionals U χ ρ)
    (axis : ∀ _ : Fin (m + 1), U →* N) (Single : SchwartzBruhat (GeneralLinear n E) → ℂ → Prop),
    ν.map α = Measure.pi (fun _ : Fin (m + 1) => μ) ∧
    (∀ h i, α (η h) i = if i = Fin.last m then
      cycleTwist σ hσ n t (α h (finRotate (m + 1) i)) else α h (finRotate (m + 1) i)) ∧
    Nonempty (π.Equiv ((FiniteTensor.external (fun _ : Fin (m + 1) => ρ)).comp α.toMonoidHom)) ∧
    (∀ i u, α (axis i u) = Pi.mulSingle i (u : GeneralLinear n E)) ∧
    (∀ i u, ψ (axis i u) = χ u) ∧
    ω ≠ 0 ∧ (∀ ℓ : functionals U χ ρ, ∃ c : ℂ, ℓ = c • ω) ∧
    (t = 0 → ∀ y, T y = y) ∧ ω.val.comp T.toLinearMap = ω.val ∧
    (∀ f, ∃ z, Single f z) ∧
    (∀ f z, Single f z → twistedDistribution μ ρ ha T.toLinearMap f = z) ∧
    ∀ f z, Match f z ↔ CycleMatch μ m Single (Hecke.TestFunction.pullback α.symm.toHomeomorph f) z

/-- The GL inputs for the product comparison, including invariance of
every Whittaker functional in the coordinates of the actual factor. -/
def CycleNormalizationStatement : Prop :=
  ∀ {F : Type l} [Field F] {E : Type e} [Field E] [Algebra F E]
    [TopologicalSpace E] [IsTopologicalRing E] [T2Space E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n m : ℕ) (t : ZMod 2)
    {H : Type g} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    (η : H ≃* H) (N : Subgroup H) (ψ : N →* ℂˣ)
    {X : Type x} [AddCommGroup X] [Module ℂ X] (π : Representation ℂ H X)
    (ha : IsAdmissible π) (Match : SchwartzBruhat H → ℂ → Prop),
    IsGLCycle.{l,e,g,v,x} σ hσ n m t ν η N ψ π Match →
    (∀ f, ∃ z, Match f z) ∧
    ∃ A : Extension η π,
      (∀ f z, Match f z → twistedDistribution ν π ha A.toLinearMap f = z) ∧
      ∀ Ω : functionals N ψ π, Ω.val.comp A.toLinearMap = Ω.val

end Langlands.Endoscopy.Tempered
