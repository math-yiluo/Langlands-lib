# Socle of induction and cosocle of opposite induction from Jacquet multiplicity one

This file states `KPInductionSocleCosocleOfJacquetMultiplicityOneStatement`, the analogue of
Mínguez's Lemme 2.3 for central covers of \(\mathrm{GL}_r(F)\): its submodule case, and its
quotient case with the standard and opposite parabolics exchanged. It states the proposition and
does not prove it.

## Setting

Let \(F\) be a non-archimedean local field (in the universe `u`), \(r,n\) natural numbers with
\((n:F)\ne 0\), and \(\sigma\) a central two-cocycle of \(\mathrm{GL}_r(F)\) with values in
\(\mu_n(F)\) (`CentralTwoCocycle`). The cover \(\tilde G=\sigma.\mathrm{Extension}\) carries
the topology of the local split data `D`, and `ε` is a faithful character of \(\mu_n(F)\)
(`FaithfulCoefficientCharacter`). Let \(B\) be a block shape of \(r\) and \(\tau\) a genuine
smooth representation of the covered standard Levi of \(B\) (`KPGenuineLeviSmoothRep`) whose
underlying smooth representation is irreducible.

The functors are the Library's normalized functors for the covers:

* \(i_B(\tau)\) is `kpNormalizedInduction σ D hn ε B`, normalized induction from the standard
  parabolic of \(B\);
* \(\bar i_B(\tau)\) is `kpOppositeNormalizedInduction σ D hn ε B`, normalized induction from
  the opposite parabolic;
* \(r_B\) is `kpNormalizedJacquet σ D hn ε B`, the normalized Jacquet module along the standard
  radical.

Jordan–Hölder multiplicity is `HasJordanHolderMultiplicity`; it presupposes a composition
series of the ambient representation.

## Statement

The proposition is the conjunction of two implications, for every such \(\sigma\), `D`, `ε`,
\(B\) and irreducible \(\tau\).

1. (Socle.) Suppose \(\tau\) occurs with Jordan–Hölder multiplicity one in
   \(r_B(i_B(\tau))\). Then there is an irreducible smooth representation \(X\) of
   \(\tilde G\) with:
   * an injective intertwiner \(X\to i_B(\tau)\) (`SmoothRep.IsSubrepresentation`);
   * every irreducible smooth \(Y\) with an injective intertwiner \(Y\to i_B(\tau)\) is
     isomorphic to \(X\);
   * \(X\) occurs in \(i_B(\tau)\) with Jordan–Hölder multiplicity one.
2. (Cosocle.) Suppose \(\tau\) occurs with Jordan–Hölder multiplicity one in
   \(r_B(\bar i_B(\tau))\). Then there is an irreducible smooth representation \(X\) of
   \(\tilde G\) with:
   * a surjective intertwiner \(\bar i_B(\tau)\to X\) (`SmoothRep.IsQuotient`);
   * every irreducible smooth \(Y\) with a surjective intertwiner \(\bar i_B(\tau)\to Y\) is
     isomorphic to \(X\);
   * \(X\) occurs in \(\bar i_B(\tau)\) with Jordan–Hölder multiplicity one.

In both parts \(X\) and \(Y\) range over smooth complex representations of \(\tilde G\) with
carriers in `Type u`. They are not required to be genuine. A subrepresentation or quotient of
a genuine representation is genuine in any case.

## Origin

Mínguez, Lemme 2.3 (journal version, p. 112), concerns \(G_n=\mathrm{GL}_n(D)\) for a central
division algebra \(D\) of finite dimension over a non-archimedean local field. Let
\(\rho_1\times\cdots\times\rho_r\) be a standard parabolically induced representation. The lemma
has two cases. If \(\rho_1\otimes\cdots\otimes\rho_r\) occurs with multiplicity one in the
standard Jacquet module \(r_\beta\) of the induction, then the induction has a unique irreducible
submodule, of multiplicity one. If it occurs with multiplicity one in the opposite Jacquet module
\(\bar r_\beta\), then the induction has a unique irreducible quotient, of multiplicity one. The
first case uses Frobenius reciprocity, Mínguez's (1.1). The second uses Casselman's reciprocity,
Mínguez's (1.2). The retained TeX file of the paper states only the submodule conclusion. The
journal version states both.

Part 1 is the covered analogue of the submodule case, with the same argument. Let
\(X\subset i_B(\tau)\) be irreducible. Frobenius reciprocity makes \(\tau\) a quotient of
\(r_B(X)\). By exactness of \(r_B\), two non-isomorphic irreducible subrepresentations, or two
occurrences of \(X\) in \(i_B(\tau)\), would give two occurrences of \(\tau\) in
\(r_B(i_B(\tau))\). Existence of \(X\) uses that \(i_B(\tau)\) has finite length (for the
covers, Kaplan–Szpruch, Theorem 3.7) and is nonzero.

Part 2 is the covered variant of the quotient case with the two parabolics exchanged. The
published case uses the opposite Jacquet module of the standard induction. Part 2 uses the
standard Jacquet module \(r_B\) of the opposite induction \(\bar i_B(\tau)\). The argument is
the same, with second adjointness in place of Frobenius reciprocity. A nonzero map
\(\bar i_B(\tau)\to X\) corresponds to a nonzero map \(\tau\to r_B(X)\). This form of second
adjointness, with opposite induction left adjoint to the standard Jacquet functor, is
Kaplan–Szpruch, Theorem 3.10, applied to the opposite parabolic. That theorem states that the
opposite Jacquet functor \(r_{U^-,1}\) is right adjoint to \(i_{U,1}\), for every parabolic
\(P=M\ltimes U\) of a finite central extension. Kaplan, Lapid and Zou record second adjointness
for the covers in Proposition 5.2(6), relation (5.4b), for admissible representations, and in
Remark 5.3 without that assumption. By (5.2) the left side of (5.4b) is the opposite induction
\(\bar i_\beta\). The journal version prints the opposite Jacquet functor \(\bar r_\beta\) on the
right side, where the standard functor \(r_\beta\) belongs. The arXiv TeX of the paper writes
\(r_\beta\).

Part 2 takes the multiplicity of \(\tau\) in \(r_B(\bar i_B(\tau))\) as its premise. In Lemma 5.8
this premise can be obtained from the standard induction. Proposition 5.2(5) gives
\(\mathrm{JH}(i_B(\tau))=\mathrm{JH}(\bar i_B(\tau))\), and \(r_B\) is exact.

Kaplan, Lapid and Zou state their Lemma 5.8 (`KPProductMultiplicityOneStatement`) without a
separate proof, as a conclusion drawn "as in" Mínguez, Proposition 2.1 and Corollaire 2.2.
Mínguez derives Corollaire 2.2 from Proposition 2.1 and Lemme 2.3. The two parts above are the
steps of Lemma 5.8 that pass from multiplicity one of \(\tau\) in a Jacquet module to the
socle of \(i_B(\tau)\) and the cosocle of \(\bar i_B(\tau)\).

## Sources

* A. Mínguez, *Sur l'irréductibilité d'une induite parabolique*, J. Reine Angew. Math. 629
  (2009), §1, (1.1) and (1.2), pp. 109–110, and §2, Proposition 2.1, Corollaire 2.2 and
  Lemme 2.3, pp. 110–112. Registered source `minguez-2009-irreductibilite-induite`; retained
  publication folder with the journal PDF and the TeX file `0709.3194.tex`.
* E. Kaplan, E. Lapid and J. Zou, *Classification of irreducible representations of metaplectic
  covers of the general linear group over a non-archimedean local field*, Represent. Theory 27
  (2023), §5.2, Proposition 5.2(3), (5), (6), p. 1069, Remark 5.3, p. 1070, and §5.5, Lemma 5.8
  with the sentence preceding it, p. 1071.
* E. Kaplan and D. Szpruch, *A note on the representation theory of central extensions of
  reductive p-adic groups*, Comm. Algebra 51 (2023), Theorem 3.7, p. 4369, and Theorem 3.10,
  p. 4370.
