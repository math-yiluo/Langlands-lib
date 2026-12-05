# Matsushima's formula for Harris Hecke multiplicities

`CMHarrisAutomorphicMatsushimaHeckeStatement` assumes a division algebra and
the Harris rank alternative \(3\le n\) or the presence of a second real
place. Fix a complex embedding of \(K\), an irreducible complexified
coefficient \(\xi\) with real central character \(\chi\), and an irreducible
admissible complex representation \(\pi\) of \(GG(\mathbb A_f)\) with
\(\pi^J\ne 0\) for a compact open subgroup \(J\).

The statement gives a finite family \(P_j\) of pairwise infinitesimally
inequivalent real representations, unitary on the norm-one slice. Each
has central character \(\chi^{-1}\) and the infinitesimal character of
\(\xi^\vee\). The family represents every real representation with these
two characters and nonzero `automorphicMultiplicity` up to infinitesimal
equivalence. In every degree \(i\) it gives the equality of complex dimensions
\[
\operatorname{finrank}_{\mathbb C}\operatorname{Hom}_{\mathcal H(J)}
      (\pi^J,M^i_J)
 =\sum_j m(\pi\otimes P_j)\,
       \operatorname{finrank}_{\mathbb C} H^i(\mathfrak g_{\mathbb C},K_\infty;
          P_j\otimes\xi).
\]
Here \(M^i_J\) is the space of \(J\)-fixed vectors of the direct sum of
`automorphicCharacterCohomologyAction` over the characters of the
positive real scalars. The automorphic multiplicity and infinitesimal
equivalence are those of `HarrisAutomorphicMultiplicity`.

The formula comes from the discrete decomposition on the compact quotient
and Matsushima's formula in Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups*, second edition (2000),
VII.5.1–5.2, pp. 147–148, in the Hecke multiplicity setting of Kottwitz,
*On the \(\lambda\)-adic representations associated to some simple Shimura
varieties*, Invent. Math. 108 (1992), p. 655. Extraction of the Hecke
multiplicity uses the simplicity of \(\pi^J\) and its distinction from the
\(J\)-fixed modules of inequivalent irreducible representations with
nonzero \(J\)-fixed vectors. The coefficient forces the inverse real
central character and the dual infinitesimal character in the
cohomological summands.
