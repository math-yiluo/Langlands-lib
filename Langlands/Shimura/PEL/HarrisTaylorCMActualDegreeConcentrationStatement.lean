import Langlands.Shimura.Unitary.SimilitudeCohomologicalForms
import Langlands.Shimura.Unitary.SimilitudePairChart
import Langlands.Shimura.Unitary.HarrisArchimedeanPair
import Langlands.Shimura.Unitary.HarrisLevels
import Langlands.Shimura.Coefficients.RegularHighestWeight

/-! # Degree concentration of the cohomology of the actual archimedean similitude pair

Let `GG` be the similitude group of `D.rationalInvolution` for a central simple unitary datum
`D` of degree `n` (a central simple algebra of dimension `n²` over the CM field `F` with an
involution of the second kind; it need not be a division algebra) with Harris charts `C` for
the CM section `harrisCMSection E (algebraMap L F) τ₀`, and let
`(𝔤, K_∞) = D.archimedeanPair C` be its archimedean pair (module
`Langlands.Shimura.Unitary.SimilitudeHarishChandraPair`). This file states that for an
irreducible admissible `(𝔤, K_∞)`-module `(ρ_∞, π_∞)` that is essentially unitarizable in the
matrix chart, and an algebraic coefficient system `ρ` over a number field `K`, absolutely
irreducible and of regular highest weight, the relative cohomology
`H^i(𝔤, K_∞; π_∞ ⊗ ξ)` with `ξ = ℂ ⊗_{K,j} W` vanishes outside degree `i = n - 1`
(`CMHarrisActualDegreeConcentrationStatement`).

The statement is used for the division-algebra case of the transfer, but no division
hypothesis enters it. It is the single-degree consequence of Vogan–Zuckerman (1984,
Theorems 5.5 and 5.6) for regular coefficients on the archimedean similitude group of
signature `(n - 1, 1)` at the distinguished real place and `(n, 0)` at the others. For a
unitary module `X` with nonzero cohomology against `F`, Theorem 5.6 supplies a θ-stable
parabolic `𝔮 = 𝔩 + 𝔲` (depending on `X`, not only on `F`) with `X ≅ A_𝔮(λ)`, `-λ` the
differential of `F/𝔲F`; Theorem 5.5 computes its cohomology. Regularity makes `𝔩` a Cartan
subalgebra, which by the construction (2.2) is the compact Cartan of `SU(n - 1, 1)`, so only
the degree `dim(𝔲 ∩ 𝔭) = n - 1` occurs, whichever parabolic arises. Kottwitz (1992, Inventiones,
printed p. 658) uses the resulting degree `dim S_K`, which is `n - 1` for these signatures.
It is the statement on the pair `D.archimedeanPair C`, with the actual
coefficient module `D.coefficientKRepresentation C ρ`, `D.coefficientLie ρ`, of the matrix-chart
results `cmHarrisMatsushimaRealReduction` (module
`Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaRealReductionProof`) and
`specialUnitaryRegularVanishing` with `p = n - 1`, for which `p (n - p) = n - 1`.

The file states the result and does not prove it. See
`HarrisTaylorCMActualDegreeConcentrationStatement.md`.
-/

noncomputable section

open scoped TensorProduct Classical

set_option autoImplicit false

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField _root_.Algebra Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [IsCMField F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))

/-- **Degree concentration on the actual archimedean similitude pair** (derived from
Vogan–Zuckerman 1984, Theorems 5.5 and 5.6, for regular coefficients; Kottwitz 1992, printed
p. 658). Here `D` is any central simple unitary datum of degree `n` with Harris charts `C`
(division is not assumed). Suppose that
`3 ≤ n` or the totally real field `E` has a real place other than `C.distinguished`. Let `K` be
a number field with an embedding `j : K → ℂ` and `ρ` an algebraic representation of
`GG ×_ℚ K` on `W` that is absolutely irreducible (irreducible over an algebraic closure of
`K`) and of regular highest weight (`IsRegularHighestWeight n ρ`). Let `(ρ_∞, π_∞)` be an
irreducible admissible `(𝔤, K_∞)`-module for `D.archimedeanPair C` (carrier in `Type`) whose
transport to the matrix pair `harrisPair` along the chart isomorphisms
`D.archimedeanCentralizerChartEquiv C` and `D.complexLieChartEquiv C` is essentially
unitarizable (`IsHarrisEssentiallyUnitarizable`). If the relative cohomology
`H^i(𝔤, K_∞; π_∞ ⊗ ξ)`, with `ξ = ℂ ⊗_{K,j} W` carrying `D.coefficientKRepresentation C ρ` and
`D.coefficientLie ρ`, is nonzero, then `i = n - 1`. -/
def CMHarrisActualDegreeConcentrationStatement : Prop :=
  (3 ≤ n ∨ ∃ τ, τ ≠ C.distinguished) →
  ∀ {K : Type} [Field K] [NumberField K] (j : K →+* ℂ)
    {W : Type} [AddCommGroup W] [Module K W]
    (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W),
    Representation.IsIrreducible (LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (ρ.act (AlgebraicClosure K))) →
    Langlands.Shimura.AlgebraInvolution.IsRegularHighestWeight n ρ →
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V]
    (ρinf : Representation ℂ (D.archimedeanCentralizer C) V)
    (πinf : D.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V),
    (D.archimedeanPair C).IsGKModule ρinf πinf → IsIrreducibleGKModule ρinf πinf →
    IsAdmissibleGKModule ρinf →
    IsHarrisEssentiallyUnitarizable
      (ρinf.comp (D.archimedeanCentralizerChartEquiv C).symm.toMonoidHom)
      (πinf.comp (D.complexLieChartEquiv C).symm.toLieHom) →
  ∀ i : ℕ,
    letI : Algebra K ℂ := j.toAlgebra
    Nontrivial ((D.archimedeanPair C).tensorCohomology ρinf πinf
      (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) i) →
    i = n - 1

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
