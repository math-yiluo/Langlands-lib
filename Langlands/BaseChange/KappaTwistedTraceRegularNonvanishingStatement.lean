import Langlands.BaseChange.KappaLift
import Mathlib.RepresentationTheory.Irreducible

/-!
# Statement: `κ`-twisted traces are detected by regularly supported test functions

Henniart–Lemaire, *Formules de caractères pour l'induction automorphe* (2010), 2.7 (printed
pp. 50–51), for a nonarchimedean local field `F` of characteristic zero. Let `κ` be a character
of `F^×`, `π` an irreducible admissible representation of `GL_n(F)` and `A` a nonzero
intertwining operator from `(κ ∘ det) ⊗ π` to `π` (`IsKappaIntertwiner κ π A`). The twisted
distribution `φ ↦ tr(π(φ) ∘ A)` is integration against a locally integrable function that is
locally constant on the regular semisimple set. The distribution is not zero, so it does not
vanish on all Schwartz–Bruhat functions supported in the regular semisimple set. This module
states that consequence and does not prove it. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u uV

/-- For a nonarchimedean local field `F` of characteristic zero, `n : ℕ` and a character `κ`
of `F^×`: for every irreducible admissible representation `π` of `GL_n(F)` on a complex vector
space `V : Type uV`, every nonzero intertwiner `A` from `(κ ∘ det) ⊗ π` to `π` and every Haar
measure `μ` on `GL_n(F)` (Borel σ-algebra), some Schwartz–Bruhat function `φ` supported in the
regular semisimple set has `tr(π(φ) ∘ A) ≠ 0` (Henniart–Lemaire 2010, 2.7). -/
def KappaTwistedTraceRegularNonvanishingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) (κ : Fˣ →* Circle),
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π), π.IsIrreducible →
      ∀ A : Module.End ℂ V, IsKappaIntertwiner κ π A →
      ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure],
        ∃ φ : SchwartzBruhat (GeneralLinear n F), IsRegularSupported φ ∧
          twistedDistribution μ π hπ A φ ≠ 0

end Langlands.BaseChange
