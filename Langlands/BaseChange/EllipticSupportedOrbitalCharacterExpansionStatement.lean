import Langlands.BaseChange.PseudoCoefficient
import Langlands.Group.GL.LocalFieldTopology
import Langlands.JacquetLanglands.EssentiallySquareIntegrable
import Langlands.JacquetLanglands.LocalCharacter
import Langlands.JacquetLanglands.RegularElliptic

/-!
# Elliptic orbital integrals of elliptically supported test functions as character sums

`EllipticSupportedOrbitalCharacterExpansionStatement` asserts that for a unitary character `χ`
of the centre `Z` of `GL_n(F)` and a compactly supported smooth function `h` whose support lies
in the regular elliptic set, the `χ`-weighted orbital integral of `h` over `GL_n(F) / Z`, as a
function of a regular elliptic element, is a finite linear combination of complex conjugates of
characters of irreducible square-integrable representations with central character `χ`
(Henniart–Lemaire 2011, II.4.9, Proposition, and II.4.10, Lemme 1, for `E = F` and `σ = 1`;
Kazhdan 1986, Theorems C and D, for a group with compact centre). Statement only; not proved
here. See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear
open Langlands.TraceFormula Langlands.JacquetLanglands

universe u uV

/-- Completeness of the discrete series characters on the regular elliptic set, tested on the
orbital integrals of a test function supported in that set (Henniart–Lemaire 2011, II.4.9,
Proposition, and II.4.10, Lemme 1, for `E = F` and `σ = 1`; Kazhdan 1986, Theorems C and D,
for a group with compact centre). Let `F` be a nonarchimedean local field of
characteristic zero and `0 < n`, with `G = GL_n(F)` carrying its Borel σ-algebra and `G / Z` the
σ-algebra `centralQuotientMeasurableSpace`. Let `χ` be a unitary character of the centre `Z`,
`μZ` a Haar measure on `Z`, `μ` a Haar measure on `G / Z`, and `h ∈ C^∞_c(G)` with support in
the regular elliptic set. Then there are finitely many irreducible square-integrable
representations `ρ_i` with central character `χ` (carriers in `Type uV`) and complex numbers
`a_i` such that for every regular elliptic `γ` and all values `θ_i` of the characters of the
`ρ_i` at `γ`,
`∫_{G/Z} ∫_Z χ(z) h(z g γ g⁻¹) dμZ(z) dμ(gZ) = ∑_i a_i conj θ_i`.
The integrand is written at the representative `Quotient.out q` of `q = gZ`; it does not depend
on the representative, since `(g z') γ (g z')⁻¹ = g γ g⁻¹` for `z'` in the centre. -/
def EllipticSupportedOrbitalCharacterExpansionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ), 0 < n →
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI := centralQuotientMeasurableSpace F n
    ∀ χ : Subgroup.center (GeneralLinear n F) →* ℂˣ, (∀ z, ‖(χ z : ℂ)‖ = 1) →
    ∀ (μZ : Measure (Subgroup.center (GeneralLinear n F))) [μZ.IsHaarMeasure]
      (μ : Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))) [μ.IsHaarMeasure]
      (h : SchwartzBruhat (GeneralLinear n F)),
      Function.support h ⊆ {g | IsRegularElliptic g} →
      ∃ (k : ℕ) (V : Fin k → Type uV) (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module ℂ (V i))
        (ρ : ∀ i, Representation ℂ (GeneralLinear n F) (V i))
        (hρ : ∀ i, IsSquareIntegrable (ρ i)) (a : Fin k → ℂ),
        (∀ i, (ρ i).IsIrreducible) ∧ (∀ i, HasCentralCharacterRep (ρ i) χ) ∧
        ∀ γ : GeneralLinear n F, IsRegularElliptic γ →
          ∀ θ : Fin k → ℂ, (∀ i, HasCharacterValue (ρ i) (hρ i).isAdmissible γ (θ i)) →
            ∫ q, (∫ z, (χ z : ℂ) * h (z.val * (Quotient.out q * γ * (Quotient.out q)⁻¹)) ∂μZ) ∂μ =
              ∑ i, a i * star (θ i)

end Langlands.BaseChange
