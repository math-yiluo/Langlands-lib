# Tempered unitary realizations of limits of discrete series with nondegenerate data

The module states two propositions and proves neither. Together they split
`ConnectedNondegenerateLimitTemperedStatement` into an analytic input from
Knapp's book, `ConnectedNondegenerateLimitTemperedRealizationStatement`, and a
reduction to that input, `ConnectedNondegenerateLimitTemperedRealizationReductionStatement`.

## The realization statement

`ConnectedNondegenerateLimitTemperedRealizationStatement` says: let \(G\) be a
connected linear real reductive group (`RealReductiveGroup` with
`[ConnectedSpace G]`), with norm-one group \({}^{0}G\) (`R.zeroGroup`) and a
Haar measure \(\mu\) on \({}^{0}G\). Let \(\mathfrak h\) be a Lie subalgebra
of the Lie algebra, and \(\lambda\) and \(\Delta\) a form and a set of forms on
\(\mathfrak h\). Let \(\delta\) be a Hilbert representation of \(G\) such that

* \(\delta\) is a limit of discrete series of data
  \((\mathfrak h,\lambda,\Delta)\) (`IsLimitOfDiscreteSeries`; in particular
  \(\mathfrak h\) is a compact Cartan subalgebra);
* the data are nondegenerate (`IsNondegenerateParameter`:
  \(\langle\lambda,\alpha\rangle\ne0\) for every simple compact root
  \(\alpha\) of \(\Delta\)).

Then there is a Hilbert representation \(\delta_0\) of \(G\), on a Hilbert
space in the same universe as that of \(\delta\), such that

* \(\delta_0\) is irreducible (`HilbertRepresentation.IsIrreducible`) and
  unitary (`HilbertRepresentation.IsUnitary`);
* \(\delta_0\) is tempered on \({}^{0}G\) for \(\mu\) (`IsTempered`);
* the Harish-Chandra modules of \(\delta\) and \(\delta_0\) are isomorphic:
  the \((\mathfrak g,K)\)-modules `GKModule.ofRepresentation` built on the
  smooth \(K\)-finite vectors `harishChandraSpace` with their canonical
  actions `harishChandraKAction` of \(K\) and `harishChandraLieAction` of
  \(\mathfrak g_{\mathbb C}\) are equivalent (`GKModule.IsEquivalent`), that
  is, a linear isomorphism between them commutes with \(K\) and with
  \(\mathfrak g_{\mathbb C}\).

The representation \(\delta\) itself is not assumed unitary: the statement
concerns the Harish-Chandra module that `IsLimitOfDiscreteSeries` fixes, and
\(\delta_0\) is a unitary tempered model of it.

### Origin

* Knapp (1986), §XII.7, printed p. 460, defines the limit of discrete
  series \(\pi(\lambda,\Delta^{+})\) of a linear connected reductive group
  with \(\operatorname{rank}G=\operatorname{rank}K\) as the image of a
  discrete series under the tensoring functor of §X.9 (printed p. 378). The
  predicate `IsLimitOfDiscreteSeries` asks that the Harish-Chandra module of
  \(\delta\) be such an image (`IsTensoringImage`).
* Theorem 12.26 (a) and (b), printed p. 460: \(\pi(\lambda,\Delta^{+})\) is
  zero or irreducible tempered, and it is nonzero exactly when
  \(\langle\lambda,\alpha\rangle\ne0\) for every simple compact root
  \(\alpha\) of \(\Delta^{+}\).
* Corollary 12.27, printed p. 461, which Knapp calls an immediate consequence
  of Theorems 12.26 and 8.53: with nondegenerate data,
  \(\pi(\lambda,\Delta^{+})\) is an irreducible tempered unitary
  representation of \(G\). Here Knapp works up to infinitesimal equivalence,
  that is, isomorphism of Harish-Chandra modules; Theorem 8.53, printed
  p. 260, characterizes an irreducible admissible representation whose
  \(K\)-finite matrix coefficients lie in \(L^{2+\varepsilon}\) for every
  \(\varepsilon>0\), and its Remarks identify such a representation, up to
  infinitesimal equivalence, with a unitary one. The statement above is this
  conclusion with "tempered" read as the Library's `IsTempered`.
* For a connected group with a compact Cartan subalgebra the split part of the
  centre of the Lie algebra is zero, so the centre is compact and \({}^{0}G=G\)
  (the Library proves the last equality as
  `RealReductiveGroup.zeroGroup_eq_top_of_isCompactCartan`); this is the
  compact-centre setting of Knapp's §VIII.7, in which Theorem 8.53 is stated.

## The reduction

`ConnectedNondegenerateLimitTemperedRealizationReductionStatement` says that
`ConnectedNondegenerateLimitTemperedRealizationStatement` implies
`ConnectedNondegenerateLimitTemperedStatement`, the assertion that a limit of
discrete series \(\delta\) with nondegenerate data of a connected group that is
unitary in its given inner product is tempered. Why it holds: the realization
statement gives an irreducible unitary tempered \(\delta_0\) whose
Harish-Chandra module is isomorphic to that of \(\delta\). An irreducible
unitary representation is admissible, and two unitary representations with
isomorphic Harish-Chandra modules, one of them irreducible and admissible, are
unitarily equivalent; this is the argument of Wallach (1988), Theorem 3.4.11,
printed pp. 85–86, by which infinitesimally equivalent irreducible unitary
representations are unitarily equivalent.
Temperedness is a condition on the \(K\)-finite matrix coefficients, so it
passes from \(\delta_0\) to \(\delta\) along a unitary equivalence.
