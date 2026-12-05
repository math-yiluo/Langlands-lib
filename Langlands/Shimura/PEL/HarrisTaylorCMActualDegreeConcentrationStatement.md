# Degree concentration of the cohomology of the actual archimedean similitude pair

This file states `CMHarrisActualDegreeConcentrationStatement` and does not prove it.

## Setting

`D : CentralSimpleUnitaryData E F A n` is a central simple unitary datum of degree `n` over
the CM extension `F / E` (with `E` totally real): `A` is a central simple `F`-algebra of
dimension `n²` with an involution of the second kind. The statement does not assume that `A`
is a division algebra; split matrix algebras are allowed. It is applied in the transfer to
the division-algebra case, where `GG` below is the group of Harris and Kottwitz. `C` are
Harris signature charts of
`D.toSecondKindInvolution` for the CM section `harrisCMSection E (algebraMap L F) τ₀`
attached to an imaginary quadratic field `L ⊆ F` and an embedding `τ₀ : L → ℂ`. Let `GG` be
the similitude group of `D.rationalInvolution` over `ℚ`. Its archimedean pair
`(𝔤, K_∞) = D.archimedeanPair C` (module `Langlands.Shimura.Unitary.SimilitudeHarishChandraPair`)
has `K_∞ = D.archimedeanCentralizer C`, the centralizer in `GG(ℝ)` of the Hodge homomorphism
(this contains the positive real scalars), and `𝔤 = D.complexLieAlgebra`. The chart
isomorphisms `D.archimedeanCentralizerChartEquiv C : K_∞ ≃* harrisKInfinity n …` and
`D.complexLieChartEquiv C : 𝔤 ≃ₗ⁅ℂ⁆ HarrisLieAlgebra n …` identify this pair with the matrix pair
`harrisPair n (E →+* ℝ) C.distinguished`, in which the group has signature `(n - 1, 1)` at the
distinguished real place `C.distinguished` of `E` and is definite at the other real places.

## Statement

Assume Harris's rank alternative: `3 ≤ n`, or `E` has a real place other than
`C.distinguished`. Let

* `K` be a number field with an embedding `j : K → ℂ` (made into the algebra structure
  `K → ℂ` in the conclusion), and `ρ` an algebraic representation of the base change
  `D.rationalInvolution.baseChange K` on a `K`-vector space `W`, which is absolutely
  irreducible (its action on `K̄ ⊗_K W`, `K̄` an algebraic closure of `K`, is irreducible)
  and has regular highest weight (`IsRegularHighestWeight n ρ`, module
  `Langlands.Shimura.Coefficients.RegularHighestWeight`);
* `(ρ_∞, π_∞)` a `(𝔤, K_∞)`-module for `D.archimedeanPair C` on a complex vector space
  `V : Type` which is irreducible and admissible (`IsIrreducibleGKModule`,
  `IsAdmissibleGKModule`), and whose transport along the two chart isomorphisms is essentially
  unitarizable in the sense of `IsHarrisEssentiallyUnitarizable` (module
  `Langlands.Shimura.Unitary.HarrisArchimedeanPair`): for some real `t` there is a positive
  definite Hermitian form `⟨·,·⟩` on `V` with `⟨ρ(k)v, ρ(k)w⟩ = |ν(k)|^t ⟨v, w⟩` for `k` in
  the chart image of `K_∞` (`ν` the multiplier) and `⟨π(x)v, w⟩ + ⟨v, π(x)w⟩ = t c ⟨v, w⟩`
  for `x = (c, X)` in the real form of the matrix Lie algebra.

The coefficient module is `ξ = ℂ ⊗_{K,j} W` with the action
`D.coefficientKRepresentation C ρ` of `K_∞` and the Lie action `D.coefficientLie ρ` of `𝔤`
(modules `Langlands.Shimura.Unitary.SimilitudeCohomologicalForms` and
`Langlands.Shimura.Unitary.SimilitudeCoefficientModule`). The conclusion is: for every
degree `i`, if the relative cohomology

`H^i(𝔤, K_∞; π_∞ ⊗ ξ) = (D.archimedeanPair C).tensorCohomology ρ_∞ π_∞ (D.coefficientKRepresentation C ρ) (D.coefficientLie ρ) i`

is nonzero (`Nontrivial`), then `i = n - 1`.

## Source

The statement is derived; it is not stated in this form in the literature. It rests on
Vogan and Zuckerman (D. A. Vogan and G. J. Zuckerman, *Unitary representations with nonzero
cohomology*, Compositio Math. 53 (1984), Theorems 5.5 and 5.6). Let `X` be the
Harish-Chandra module of an irreducible unitary representation with nonzero relative
cohomology against an irreducible finite-dimensional representation `F`. Theorem 5.6
supplies a θ-stable parabolic subalgebra `𝔮 = 𝔩 + 𝔲` for which `F/𝔲F` is a one-dimensional
unitary representation of `L`; with `-λ` its differential, `X` is isomorphic to `A_𝔮(λ)`.
The parabolic depends on `X` and not only on `F`: for `SU(1, 1)` and a regular `F`, the two
opposite θ-stable Borel subalgebras give two discrete series with the same coefficient.
Theorem 5.5 then computes the cohomology of `A_𝔮(λ)` from the noncompact directions `𝔩 ∩ 𝔭`
and `𝔲 ∩ 𝔭` of the Levi factor and the nilradical. For a regular highest weight of `F`, the
Levi factor `𝔩` is a Cartan subalgebra; by the construction of θ-stable parabolics in §2
(2.2) of that paper it contains a compact Cartan subalgebra, here that of `SU(n - 1, 1)`, the
only noncompact factor of the derived group at infinity. So `𝔩 ∩ 𝔭 = 0` and the cohomology
lies in the single degree `dim(𝔲 ∩ 𝔭) = (n - 1) · 1 = n - 1`, whichever parabolic occurs.
For groups with no compact Cartan subgroup, regularity does not give a single degree (for
example, `SL₂(ℂ)` viewed as a real group has nonzero cohomology in degrees 1 and 2 against a
regular coefficient). The central directions of the similitude group lie in `K_∞` and
contribute nothing.

Kottwitz (R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), §1, printed pp. 654–655 and 658) uses this for the
similitude groups of his unitary signatures, with the degree given as `dim S_K`, the
dimension of the Shimura variety. For Harris's signatures (`(n - 1, 1)` at the distinguished
real place and definite at the others) this dimension is `n - 1`.

## Relation to the matrix chart

The statement is the transport to the actual pair `D.archimedeanPair C`, with the actual
coefficient module, of two results stated in the matrix chart:

* `CMHarrisMatsushimaRealReductionStatement` (module
  `Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaInputs`, proved as
  `cmHarrisMatsushimaRealReduction` in
  `Langlands.Shimura.PEL.HarrisTaylorCMMatsushimaRealReductionProof`), which reduces a nonzero
  `H^i(harrisPair; π ⊗ ξ)` with the same hypotheses on `ρ` and on the module to a nonzero
  relative cohomology `H^i(𝔰𝔩_n(ℂ), 𝔨; X ⊗ F)` of `SU(n - 1, 1)` with `X` irreducible
  admissible unitarizable and `F` of regular highest weight;
* `SpecialUnitaryRegularVanishingStatement` with `p = n - 1` (proved as
  `specialUnitaryRegularVanishing` in
  `Langlands.Representation.Archimedean.SpecialUnitaryRegularVanishingProof`), by which that
  cohomology vanishes outside degree `p (n - p) = n - 1`.

The hypotheses of the statement are those of `CMHarrisMatsushimaRealReductionStatement`, with
the module given on the actual pair rather than on `harrisPair`; essential unitarizability is
imposed in the chart, where it is defined. The coefficient actions are fixed by `ρ` and are
not hypotheses. In the chart the coefficient group action is
`cmHarrisRealCoefficientRep D C ρ`, and `CMHarrisMatsushimaRealReductionStatement` asks for
a Lie action `σ` on the coefficient that is a Harris differential of it
(`IsHarrisDifferential`). The transport uses for `σ` the matrix Lie action that corresponds
to `D.coefficientLie ρ` under `D.complexLieChartEquiv C`; that this is the differential of
`cmHarrisRealCoefficientRep D C ρ` along the chart is what makes the actual cohomology the
cohomology to which the matrix-chart reduction applies. The statement is used for the archimedean
component of an automorphic representation of `GG` occurring in the cohomology of the
Harris–Kottwitz Shimura varieties, whose pair is `D.archimedeanPair C`.
