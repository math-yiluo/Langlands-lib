# Semi-global transfer and the ordinary unitary invariant character

`CompoundDescent` compares two recursions on the interval of Levi
subgroups above \(M\). The ordinary one uses Arthur, *A stable trace
formula I*, §2, pp. 26–27, (2.3), and §3, pp. 38–39. The comparison
is motivated by the compound forms at \(X=0\) of §6, pp. 88–89,
especially Proposition 6.3 and the row in (6.6). The semi-global
one uses Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.4.6–X.4.8, pp. 1197–1200. We prove a conditional
limit comparison for a finite row on the **unitary** dual.

## Inputs

Fix ordinary `CharacterData` at a level and a `PlaceComparison`
\(Q\) on a regular parameter set \(R\). Its test spaces, orbital
quotients, splitting formulas, local transfer families and
integrability hypotheses are those of `SemiGlobalTransfer`.
The order embedding `index` identifies its global Levi interval
with the overgroups of \(M\), carrying `Q.g` to the ambient group.
The linear maps `test` take level tests to tests on this interval.
For \(h<g\), the semi-global Levi map applied to the test at \(g\)
must equal the orbital **class** of the test at \(h\) obtained from
the ordinary lift. Representatives need not coincide.

Write \(\Delta(\pi)\) for `delta`, a finitely supported complex
function on ordinary unitary classes of \(M\). With \(N\) the image
of \(g\), the remaining compatibility `weighted` is
\[
 \lim_{z\to0,\ z\in R} J_{0,z,g}(\mathrm{test}_g f)
   = \sum_\pi \Delta(\pi) J_M^N(\pi,f).
\]
The right side uses `D.weighted`. The normalization of the test
maps, measures, central characters, height and transfer coefficients
needed to obtain these hypotheses in the untwisted case is left
open. No identification of the invariant characters is assumed.

## Comparison

`row` is the same finite linear combination of
`invariantCharacterLinear`. The proof removes terms outside the
interval using `invariantCharacterOn_zero`, reindexes the other
strict Levi subgroups using the embedding, and interchanges two
finite sums. There is no Weyl ratio in this subtraction.
`invariant_limit` now follows by induction over the interval.
Each subtracted term tends to its own ordinary row by the
induction hypothesis and compatibility on orbital classes.
`Q.recGlobal` gives the recursion on \(R\), which suffices for
the limit within \(R\).

The map `input` sends the test at `Q.g` to the common quotient
using the inverse source identification. `ordinary_limit` applies
the induction there. `endoscopic_limit_of_local` uses the splitting
implication in `semiGlobalTransfer` under eventual local equality.
`endoscopic_limit` obtains this equality from `Q.UnitaryCentre`
using the same theorem. Its local argument uses X.4.5(ii),
pp. 1195–1196, with the geometric comparison and descent inputs
of the local families. Finally, if zero belongs to the closure
of \(R\), `extension` identifies any weak extension of the
endoscopic family on the common quotient, pulled back by `input`,
with the ordinary row by uniqueness of limits.

This gives a way to compare compound characters once the weighted
limit and the indicated data are available. It leaves the
construction of those data, the full spectral bases, the
nonunitary case, and the vanishing and stability assertions of
the local theorems unresolved.
