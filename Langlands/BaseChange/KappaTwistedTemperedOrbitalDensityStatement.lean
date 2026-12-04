import Langlands.BaseChange.KappaLift
import Langlands.BaseChange.PseudoCoefficient
import Langlands.ClassFieldTheory.Local.Norms

/-!
# Statement: tempered `κ`-twisted traces detect regular `κ`-orbital integrals

Let `F` be a nonarchimedean local field of characteristic zero, `E/F` a cyclic extension of
degree `d` with generator `σ`, and `κ` a continuous character of `F^×` whose kernel is the
norm group of `E`. Let `φ` be a Schwartz–Bruhat function on `GL_n(F)`, `0 < n`. Suppose
`tr(π(φ) ∘ A) = 0` for every irreducible admissible tempered representation `π` of `GL_n(F)`
and every nonzero `A` intertwining `(κ ∘ det) ⊗ π` with `π` (`IsKappaIntertwiner`). Then the
`κ ∘ det`-weighted orbital integral `kappaOrbitalIntegral` of `φ` vanishes at every regular
semisimple element, for every Haar measure on its centralizer and every compatible quotient
measure. This is Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental* (1991), Lemme III.1 (printed pp. 858–859), stated there
for the elements of `GL_m(E)` that are regular in `GL_n(F)`. Statement only; not proved here.
See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Langlands.QuotientIntegration Langlands.JacquetLanglands
  Langlands.HarmonicAnalysis

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Waldspurger 1991, Lemme III.1, for every regular semisimple element. For a
nonarchimedean local field `F` of characteristic zero, a nonarchimedean local field `E` that
is a finite `F`-algebra with its module topology and is cyclic of degree `d` with generator
`σ`, `0 < n`, and a continuous character `κ` of `F^×` with kernel the norm subgroup of `E^×`:
for every Haar measure `μ` on `GL_n(F)` (Borel σ-algebra) and every Schwartz–Bruhat function
`φ` on `GL_n(F)` such that `tr(π(φ) ∘ A) = 0` for every irreducible admissible tempered
representation `π` of `GL_n(F)` on a complex vector space in `Type uW`, every admissibility
proof and every `A` with `IsKappaIntertwiner κ π A`, the `κ`-orbital integral of `φ` vanishes
at every regular semisimple `γ`, for every right Haar measure on the centralizer of `γ` and
every quotient measure compatible with it and with `μ`. -/
def KappaTwistedTemperedOrbitalDensityStatement.{u, v, uW} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ : E ≃ₐ[F] E) (d n : ℕ), IsCyclicAlgebra σ d → 0 < n →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
      (φ : SchwartzBruhat (GeneralLinear n F)),
      (∀ (W : Type uW) [AddCommGroup W] [Module ℂ W]
        (π : Representation ℂ (GeneralLinear n F) W) (hπ : IsAdmissible π),
        π.IsIrreducible → IsTemperedRep π →
          ∀ A : Module.End ℂ W, IsKappaIntertwiner κ π A →
            twistedDistribution μ π hπ A φ = 0) →
      ∀ γ : GeneralLinear n F, IsRegularSemisimple γ →
        ∀ (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
          (νγ : Measure (LeftQuotient (glCentralizer γ))),
          IsCompatible (glCentralizer γ) μ μγ νγ →
            kappaOrbitalIntegral κ γ νγ (φ : GeneralLinear n F → ℂ) = 0

end Langlands.BaseChange
