# Local vanishing of nonnegative character coefficients

`HeckeLocalStatement` is a conditional form of Lemma 3.5.2 of Arthur,
*The Endoscopic Classification of Representations*, §3.5, pp. 157–160.
It separates the bounded interpolation used in (3.5.7)–(3.5.8) from the
argument with a maximal exponent and minimal Levi dimension.

## Tests and expansions

`LocalFamily` takes a finite set of local coordinates. In Arthur these
run over the general local endoscopic data, including nonelliptic ones.
`Fam` consists of tuples of tests in the specified subspaces \(Q_e\)
with one common source test matching all their stable orbital rows. The
endoscopy programme supplies the coordinates, symmetric test spaces and
orbital maps. No independent choice of a source at each coordinate is
allowed.

A `Bound` gives, at every coordinate, a finite-dimensional space of
functions on the compact subgroup \(K_e\) containing both the left and
right coefficient functions of the tests. For a fixed list of compact
types one takes the span of their matrix coefficients and those of their
duals. For invariance under an open subgroup of a compact open \(K_e\)
one can use the functions on the finite quotient by its normal core.
`Expansion` uses integrated characters of topologically irreducible
representations, with nonnegative real coefficients. `Bounded` asks for
uniform finite support of their weighted evaluations at each such bound.

## The local inputs

`Rows` records a finite expansion for each index \(l\). An occurrence
\(j\) specifies the ambient group, a descent of its tests to a Levi,
a lifted trace there, an outer orbit \(o(j)\) on that Levi, and a
positive multiplicity \(\gamma_j\). Occurrences are retained separately
when a Levi embeds in several ways. `Expands` is the character formula
after the regrouping on p. 158,

\[
 \chi_l(X)=\sum_{j\in T_l} n_{lj}\gamma_j\,\mathrm{trace}_j(X).
\]

The traces in this expansion can depend on the ambient coordinate even
within one orbit. `basis` gives the reference lifted traces on symmetric
Levi tests. The trace Paley–Wiener and transfer inputs on pp. 158–159 are
expressed by two hypotheses.

* `Interpolates` asks for arbitrary simultaneous values on a finite
  set of distinct reference orbits on a single Levi.
* `Sections` fixes a Hecke bound and a set of orbits on that Levi
  containing the desired orbit. For any finite list of occurrences and
  given reference tests there is a compatible family within the bound
  whose listed traces agree with the common reference values on this
  set and vanish elsewhere on the list. The bound is chosen before
  the finite list. This is the bounded extension of the common cuspidal
  data used here.

These are local harmonic analysis hypotheses for the trace formula and
endoscopy programmes. The local character theory on pp. 154–157 and
159–160 supplies `Expands`, the nonzero diagonal, `FiniteBlocks` and
`Triangular`. For the latter two conditions only the following properties
of the block and order are used. Every orbit lies in a finite set closed
under passing from a nonzero occurrence to the leading orbit of its
character. The exponent norm can only increase in this passage. At equal
norm the Levi dimension can only decrease, and equality of both invariants
forces the coefficient \(n_{lj}\) to be strictly positive.

## Conclusions

For any orbit \(o\) define

\[
 a_o(l)=\sum_{j\in T_l,\ o(j)=o}n_{lj}\gamma_j .
\]

One bound works for realizing \(\chi_l(X)=a_o(l)\) on any prescribed
finite list of indices. With `Bounded`, the weighted row \(c_l a_o(l)\)
has finite support and one family realizes it on **all** indices.
Consequently the zero identity on compatible families gives
\(\sum_l c_l a_o(l)=0\) for every \(o\), as in (3.5.8). With the two
block and order hypotheses, every \(c_l\) vanishes. Neither finite
support of the entire expansion nor a same-degree local endoscopic
classification is assumed.
