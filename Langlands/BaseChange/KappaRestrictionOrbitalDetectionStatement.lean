import Langlands.BaseChange.KappaLift
import Langlands.BaseChange.PseudoCoefficient
import Langlands.ClassFieldTheory.Local.Norms

/-!
# Statement: irreducible `κ`-twisted traces detect `κ`-orbital integrals on open sets of `GL_m(E)`

Let `E/F` be a cyclic extension of degree `d` of nonarchimedean local fields of characteristic
zero, `b` an `F`-basis of `E`, `κ` a continuous character of `F^×` whose kernel is the norm
subgroup of `E`, and `m > 0`. Let `φ` be a Schwartz–Bruhat function on `GL_{md}(F)` such that
`tr(π(φ) ∘ A) = 0` for every irreducible admissible representation `π` of `GL_{md}(F)` and every
nonzero `A` intertwining `(κ ∘ det) ⊗ π` with `π`. Then for every nonempty open set `U` of
`GL_m(E)` whose image under `restrictionEmbedding b m` consists of regular semisimple elements,
the `κ`-orbital integrals of `φ` cannot be nonzero at all points of the image of `U` for all
compatible measures. This is the `κ`-twisted form, for the elements of `GL_m(E)`, of the global
argument of Deligne–Kazhdan–Vignéras (1984), A.2.c–d, which Waldspurger (1991), Lemme III.1,
proposes to adapt. Statement only; not proved here. See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory Langlands.QuotientIntegration Langlands.JacquetLanglands
  Langlands.HarmonicAnalysis

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Let `F` be a nonarchimedean local field of characteristic zero and `E` a nonarchimedean
local field that is a finite-dimensional `F`-algebra with its module topology and is cyclic of
degree `d` with generator `σ`. Let `m > 0`, `b` an `F`-basis of `E` indexed by `Fin d`, and
`κ : F^× → S¹` a continuous character with kernel `LocalClassField.normSubgroup F E`. Give
`GL_{md}(F)` its Borel σ-algebra, and let `μ` be a Haar measure and `φ` a Schwartz–Bruhat
function on it such that `tr(π(φ) ∘ A) = 0` for every irreducible admissible representation `π`
of `GL_{md}(F)` on a complex vector space in `Type uV`, every admissibility proof and every `A`
with `IsKappaIntertwiner κ π A`. Then for every nonempty open set `U ⊆ GL_m(E)` such that
`restrictionEmbedding b m h` is regular semisimple for all `h ∈ U`, it is not the case that
`kappaOrbitalIntegral κ (restrictionEmbedding b m h) νh φ ≠ 0` for all `h ∈ U`, all Haar
measures `μ'` on `GL_{md}(F)`, all right-invariant Haar measures `μh` on the centralizer of
`restrictionEmbedding b m h` and all quotient measures `νh` compatible with `μ'` and `μh`. -/
def KappaRestrictionOrbitalDetectionStatement.{u, v, uV} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ : E ≃ₐ[F] E) (d m : ℕ), IsCyclicAlgebra σ d → 0 < m →
    ∀ (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle), Continuous κ →
    κ.ker = LocalClassField.normSubgroup F E →
    haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
    letI : MeasurableSpace (GeneralLinear (m * d) F) := borel _
    haveI : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear (m * d) F)) [μ.IsHaarMeasure]
      (φ : SchwartzBruhat (GeneralLinear (m * d) F)),
      (∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
        (π : Representation ℂ (GeneralLinear (m * d) F) V) (hπ : IsAdmissible π),
        π.IsIrreducible →
          ∀ A : Module.End ℂ V, IsKappaIntertwiner κ π A →
            twistedDistribution μ π hπ A φ = 0) →
      ∀ U : Set (GeneralLinear m E), IsOpen U → U.Nonempty →
        (∀ h ∈ U, IsRegularSemisimple (restrictionEmbedding b m h)) →
        ¬ ∀ h ∈ U,
            ∀ (μ' : Measure (GeneralLinear (m * d) F)) [μ'.IsHaarMeasure]
              (μh : Measure (glCentralizer (restrictionEmbedding b m h))) [μh.IsHaarMeasure]
              [μh.IsMulRightInvariant]
              (νh : Measure (LeftQuotient (glCentralizer (restrictionEmbedding b m h)))),
              IsCompatible (glCentralizer (restrictionEmbedding b m h)) μ' μh νh →
                kappaOrbitalIntegral κ (restrictionEmbedding b m h) νh
                  (φ : GeneralLinear (m * d) F → ℂ) ≠ 0

end Langlands.BaseChange
