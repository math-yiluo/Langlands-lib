import Langlands.BaseChange.CyclicInductionDiscreteSeriesLiftStatement
import Langlands.BaseChange.EllipticSupport
import Langlands.BaseChange.PseudoCoefficient

/-!
# Statement: generic unitarizable `κ`-elliptic representations are tempered

Henniart–Herb, *Automorphic induction for `GL(n)` (over local non-archimedean fields)* (1995),
5.3, Lemma and Corollary 1 (printed pp. 151–152), with Lemma 2 of 4.6 (printed p. 150): a
generic irreducible representation of `GL_n(F)`, `n = md`, whose `κ`-twisted character is not
identically zero on the regular elliptic set is essentially `κ`-discrete, in particular a twist
of a tempered representation by a character of `F^×`. If it is moreover unitarizable, the twisting
character is unitary and the representation is tempered.

In the setting of `CyclicInductionDiscreteSeriesTemperedStatement` (without the data `b`, `e₀`
of the transfer factor) and in distribution form: let `π` be an irreducible admissible
unitarizable generic representation of `GL_{md}(F)` and `A` a `κ`-intertwiner of `π`
(`IsKappaIntertwiner κ π A`). If `twistedDistribution μG π hπ A φ ≠ 0` for a Haar measure `μG`
and a Schwartz–Bruhat function `φ` supported in the regular elliptic set
(`IsEllipticSupported`), then `π` is tempered (`IsTemperedRep`). See the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u v uV

/-- Henniart–Herb 5.3, Corollary 1, with unitarity: an irreducible admissible unitarizable
generic representation `π` of `GL_{md}(F)` with a `κ`-intertwiner `A` whose `κ`-twisted
distribution `φ ↦ tr(π(φ) ∘ A)` is nonzero on some Schwartz–Bruhat function supported in the
regular elliptic set is tempered. -/
def CyclicInductionKappaEllipticGenericTemperedStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (σ₀ : E ≃ₐ[F] E) (d m : ℕ), IsCyclicAlgebra σ₀ d → 0 < m →
    ∀ (κ : Fˣ →* Circle), Continuous κ → κ.ker = LocalClassField.normSubgroup F E →
    ∀ (V : Type uV) [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear (m * d) F) V) (hπ : IsAdmissible π)
      (A : Module.End ℂ V),
      π.IsIrreducible → IsUnitarizable π →
      (∃ (r : ℕ) (hr : r + 1 = m * d) (ψ : UnitaryAdditiveCharacter F),
        Whittaker.IsGeneric ψ r
          (π.comp (GeneralLinear.reindex (R := F) (finCongr hr)).toMonoidHom)) →
      IsKappaIntertwiner κ π A →
      haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
      letI : MeasurableSpace (GeneralLinear (m * d) F) := borel _
      haveI : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
      ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
        (φ : SchwartzBruhat (GeneralLinear (m * d) F)),
        IsEllipticSupported (φ : GeneralLinear (m * d) F → ℂ) →
        twistedDistribution μG π hπ A φ ≠ 0 → IsTemperedRep π

end Langlands.BaseChange
