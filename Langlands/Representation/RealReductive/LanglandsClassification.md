# The Langlands classification of linear real reductive groups

The classification statements apply to groups of inner type. The inducing data and
quotient predicates are defined in `LanglandsClassification.Data`.

- `LanglandsQuotientUniqueStatement` gives the largest proper submodule as the kernel of
  the intertwiner to the opposite induction. In the right covariance convention,
  for smooth representatives \(F\) and \(F'\) of a Harish-Chandra vector and its image,
  the formula is
  \[
    \langle z,F'(g)\rangle =
      \int_{\overline N} \langle z,F(gn)\rangle\,d\mu(n).
  \]
  The scalar integral is absolutely convergent for every \(g\) and every \(z\) finite
  under the maximal compact subgroup of the zero Levi. Reversing the regular element
  defines the opposite chamber with the same inducing group and exponent. The statement
  gives the irreducible quotient of the Harish-Chandra module by this kernel and its
  uniqueness up to equivalence.
- `LanglandsQuotientInjectiveStatement` compares irreducible quotients up to
  \((\mathfrak g_{\mathbb C},K)\)-equivalence. The conjugation condition transports the
  parabolic subgroup, split subspace, exponent, and inducing representation by the same
  element of \(K\).
- `LanglandsQuotientExhaustiveStatement` gives a datum for every irreducible admissible
  Harish-Chandra module. `LanglandsClassificationStatement` states the conjunction.

Knapp, *Representation Theory of Semisimple Groups* (1986), §VIII.15, printed pp. 266–267,
and Theorem 8.54 give the classification. Borel–Wallach, *Continuous Cohomology, Discrete
Subgroups, and Representations of Reductive Groups* (2000), IV.3–IV.4, printed pp. 81–86,
give the intertwining integral and the largest proper kernel. IV.3.6 and IV.4.2–4.4,
printed pp. 83–84, use absolutely convergent scalar pairings, and IV.4.5–4.6 identifies
the largest proper kernel. Their left covariance formula becomes the right covariance
formula by inverting the argument. Langlands, *On the Classification of Irreducible
Representations of Real Algebraic Groups* (1973), printed pp. 52–53 and 58, gives the
quotient, disjointness and exhaustion.

### Remark on Bochner integrability

Take the \((2,1)\) parabolic of \(\mathrm{SL}_3(\mathbb R)\), with
\(H_0=\operatorname{diag}(1,1,-2)\) and \(\nu(H_0)=1\). Take the irreducible tempered even
spherical principal series at parameter zero on the determinant-unit Levi and the
constant compact section with a nonzero Levi compact-fixed value \(v\).
Write the opposite unipotent element as
\[
  \bar n(y)=\begin{pmatrix} I_2&0\\ y^{\mathsf T}&1\end{pmatrix},
  \qquad y\in\mathbb R^2.
\]
In its compact-parabolic factorization the split factor is
\(\exp((\log t)H_0)\), with \(t^4=1+\lVert y\rVert^2\) by the Gram determinant of
the first two columns. Since \(\rho(H_0)=3\) and the Levi action is unitary,
\(\lVert F(\bar n(y))\rVert=\lVert v\rVert/(1+\lVert y\rVert^2)\).
This norm has infinite integral against Haar measure on \(\mathbb R^2\) even
though \(\nu\) is in the open positive chamber.

The statements in `Langlands.RealReductive` concern Harish-Chandra modules of
linear real reductive groups. `LanglandsQuotientUniqueStatement` and
`LanglandsClassificationStatement` in
`Langlands.Aubert.General.RepresentedParabolic` concern the non-archimedean
classification.
