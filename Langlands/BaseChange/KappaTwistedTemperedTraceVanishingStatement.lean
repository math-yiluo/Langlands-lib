import Langlands.BaseChange.KappaLift
import Langlands.BaseChange.PseudoCoefficient

/-!
# Statement: `κ`-twisted traces vanishing on the tempered spectrum vanish everywhere

Let `F` be a nonarchimedean local field of characteristic zero, `n > 0`, and `κ` a continuous
character of `F^×` of finite order. If a Schwartz–Bruhat function `φ` on `GL_n(F)` satisfies
`tr(π(φ) ∘ A) = 0` for every irreducible admissible tempered representation `π` and every
nonzero `A` intertwining `(κ ∘ det) ⊗ π` with `π` (`IsKappaIntertwiner`), then the same
vanishing holds for every irreducible admissible representation `π`. This is the `κ`-twisted
form of Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
`p`-adiques* (1984), A.2.a, Variante 1 (printed p. 45): a density argument with the Langlands
classification. Statement only; not proved here. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Langlands.HarmonicAnalysis

/-- Vanishing of the `κ`-twisted traces of a Schwartz–Bruhat function on the irreducible
admissible tempered representations of `GL_n(F)` implies their vanishing on all irreducible
admissible representations. Here `F` is a nonarchimedean local field of characteristic zero,
`0 < n`, `κ` is a continuous character of `F^×` with `κ ^ d = 1` for some `0 < d`, `μ` is a
Haar measure on `GL_n(F)` (Borel σ-algebra), the hypothesis ranges over representations on
complex vector spaces in `Type uW`, and the conclusion over representations on complex vector
spaces in `Type uV`. -/
def KappaTwistedTemperedTraceVanishingStatement.{u, uW, uV} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n d : ℕ), 0 < n → 0 < d →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ ^ d = 1 →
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
      ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π),
        π.IsIrreducible →
          ∀ A : Module.End ℂ V, IsKappaIntertwiner κ π A →
            twistedDistribution μ π hπ A φ = 0

end Langlands.BaseChange
