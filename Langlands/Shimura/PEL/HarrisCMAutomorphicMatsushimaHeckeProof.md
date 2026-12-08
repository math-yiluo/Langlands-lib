# Proof of Matsushima's formula for Harris Hecke multiplicities

The module `Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeProof` proves

* `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.cmHarrisAutomorphicMatsushimaHecke :
  CMHarrisAutomorphicMatsushimaHeckeStatement D C ρ`

for every central simple unitary datum \(D\) over a CM extension \(F/E\) with Harris
signature charts \(C\), and every coefficient representation \(\rho\) of the Harris
similitude group \(GG\) on a finite-dimensional vector space \(W\) over a number field
\(K\) (`[Module.Finite K W]`). The statement is that of
`Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeStatement`. Assume that the
algebra of \(D\) is a division algebra and the Harris rank alternative (\(3\le n\), or a
real place other than the distinguished one). Fix an embedding \(K\to\mathbb C\) and
assume that the complexified coefficient \(\xi\) of \(\rho\) is irreducible
(`IsIrreducibleCoefficient`) with real central character \(\chi\). Let \(\pi\) be an
irreducible admissible complex representation of \(GG(\mathbb A_f)\) with
\(\pi^J\ne 0\) for a compact open subgroup \(J\). Let \(M^i_J\) be the space of
\(J\)-fixed vectors of the direct sum of `automorphicCharacterCohomologyAction` over the
characters of the positive real scalars, with its \(\mathcal H(J)\)-action. Then there
is a finite family \(P_j\) of pairwise infinitesimally inequivalent real representations
of \(GG(\mathbb R)\) (`RealRepresentation D C`), each unitary on the norm-one group, with central character
\(\chi^{-1}\) and the infinitesimal character of \(\xi^\vee\). Every real representation
with these two characters and nonzero `automorphicMultiplicity` with \(\pi\) is
infinitesimally equivalent to one of the \(P_j\). In every degree \(i\),
\[
\operatorname{finrank}_{\mathbb C}\operatorname{Hom}_{\mathcal H(J)}(\pi^J,M^i_J)
 =\sum_j m(\pi\otimes P_j)\,
   \operatorname{finrank}_{\mathbb C}H^i(\mathfrak g_{\mathbb C},K_\infty;P_j\otimes\xi).
\]
This is Matsushima's formula (Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, second edition (2000),
VII.5.1–5.2) in the Hecke multiplicity form of Kottwitz, *On the \(\lambda\)-adic
representations associated to some simple Shimura varieties*, Invent. Math. 108 (1992),
p. 655.

## Proof

The proof is a single application of
`cmHarrisAutomorphicMatsushimaHecke_of_inputs D C ρ h13 h2 h4` from
`Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeReduction`. That theorem derives
the formula from three analytic propositions stated in
`Langlands.Shimura.PEL.HarrisCMAutomorphicMatsushimaHeckeInputs`; its page
`HarrisCMAutomorphicMatsushimaHeckeReduction.md` describes the derivation (finiteness of
the relevant summands, classes of infinitesimal equivalence, multiplicity counts and the
regrouped sum). The three propositions are supplied by Library theorems:

* `h13 : HarrisAutomorphicCharacterSpectralDecompositionStatement D C`, the discrete
  decomposition of the automorphic forms \(\mathcal A_{\chi_0}\) of a character
  \(\chi_0\) of the positive real scalars into the images of injective intertwining maps
  \(\Psi_t:(P_t)_{K_\infty}\otimes U_t\to\mathcal A_{\chi_0}\), is
  `harrisAutomorphicCharacterSpectralDecomposition D C` from
  `Langlands.Shimura.PEL.HarrisAutomorphicCharacterSpectralDecomposition`.
* `h2 : HarrisAutomorphicCharacterFiniteLengthStatement D C`, Harish-Chandra's
  finiteness (an independent family of nonzero \((\mathfrak g_{\mathbb C},K_\infty)\)-stable
  subspaces of \(J\)-fixed forms in \(\mathcal A_{\chi_0}\) with a given infinitesimal
  character is finite), is obtained from the conditional theorem
  `harrisAutomorphicCharacterFiniteLength_of_levelAdmissible D C` of
  `Langlands.Shimura.PEL.HarrisAutomorphicCharacterFiniteLengthReduction`, applied to its
  two premises:
  - `harrisAutomorphicLevelAdmissible D C` from
    `Langlands.Shimura.PEL.HarrisAutomorphicLevelAdmissibleProof`, the admissibility for
    \(K_\infty\) of such subspaces at a fixed level and infinitesimal character
    (Borel–Jacquet, *Automorphic forms and automorphic representations* (1979), §4.3(i));
  - `KottwitzReal.harrisGKFiniteness.{0, 0, 0, 0} D C` from
    `Langlands.Shimura.PEL.HarrisGKFinitenessProof`, the finiteness up to isomorphism of
    irreducible admissible \((\mathfrak g_{\mathbb C},K_\infty)\)-modules with a given
    infinitesimal character for the Harris real pair (Wallach, *Real Reductive Groups I*
    (1988), Theorem 5.5.6), used at the universe levels of the reduction.
* `h4 : HarrisRealFinitePartIrreducibilityStatement.{0, 0, 0, 0} D C`, the irreducibility
  of the \((\mathfrak g_{\mathbb C},K_\infty)\)-module of \(K_\infty\)-finite vectors of a
  continuous, topologically irreducible, \(K_\infty\)-admissible Hilbert representation of
  \(GG(\mathbb R)\) (a `RealRepresentation D C`) with a central character, under the rank
  alternative (Wallach, *Real Reductive Groups I*, Theorem 3.4.12), is
  `KottwitzReal.harrisRealFinitePartIrreducibility.{0, 0, 0, 0} D C` from
  `Langlands.Shimura.PEL.HarrisRealFinitePartIrreducibility`.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
