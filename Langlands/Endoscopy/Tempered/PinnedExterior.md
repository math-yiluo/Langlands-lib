# From the conjugate parabolic to the exterior equations

The theorem `pinnedExterior` proves `PinnedExteriorStatement`: at a table
place whose ambient group is even orthogonal, pinned rank-one comparisons on
the conjugate parabolic, together with connected multiplicity one on the
residual group, give `S.ExteriorCell`. This is an intermediate step towards
the exterior action in Appendix D.2 of Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, pp. 181–182, using Theorem 1.8.1(1)
on p. 27. The proof below is a deduction from Library results; it combines
the exceptional comparison of normalized operators with the count of residual
Whittaker forms. The module also proves two intermediate theorems,
`PinnedExteriorLine.equation` and `PinnedExterior.equations`.

## One inducing form: `PinnedExteriorLine.equation`

Let $D$ be the original parabolic, $\varepsilon$ a conjugator from $D$ to
$Q$ and $w$ a self-lift for $D$. From `PinnedExteriorLine` the proof
obtains the pinned data, the line $\pi(z)$ through $\tau$, the families $J$
and $R$ on $Q$ for the residual lift, and the line evaluations $y$. The
supplied equalities identify the subgroup $U$, the character $\chi$, the
cell $C'$ of the evaluations, the cell $C$, the form $\omega$, the inducing
representation $\pi(0)=\tau$ and the translated operator $T$; after these
substitutions the two Whittaker functionals are

- $\Lambda' = y.\Omega(0)$ on the conjugate parabolic $Q$, and
- $\Lambda = \varepsilon.\mathrm{target}(w, \pi(0), y.\Omega_w(0))$ on
  the original parabolic $D$.

The Jacquet value of $\Lambda'$ on $C'$ for $\omega$ is the anonymous
constructor of `JacquetValue` with the compact subgroup `y.K`, the line
$\pi$, the family `y.Ω`, the sets `y.S` and `y.A`, the hypothesis that the
long element of the cell lies in `y.K`, and the continuation `y.source`.
The Jacquet value of $\Lambda$ on $C$ is a hypothesis of
`PinnedExteriorLine`. The exceptional equation
`w.ExceptionalEquation ε τ T Λ' Λ` is the theorem
`GenericIntertwining.PairAssembly.PinnedLine.exceptional`, applied to the
decomposition of the Arthur line $A$ along the inversion list, the transport
under the signed permutation, the absence of repetitions and the equality of
the list with the inversion set, the hypothesis $\varepsilon.\mathrm{rep}\in
y.K$, the point of the continuation set, the pinned line, and the second line
$B$ with permuted roots, equal punctured germs of $L$ at $0$ and $1$ and of
$\epsilon$ at $0$, and the normalization
$R(z) = B.\mathrm{scalar}(\lambda, z)^{-1} J(z)$ near zero off zero.

## One cell for all forms: `PinnedExterior.equations`

The theorem `PinnedExterior.equations` derives
`ExteriorEquations H U χ δ D w τ T L` from
`PinnedExterior σ H U χ δ hδ D w τ T L`. The exterior representative,
smoothness, closedness of the parabolic and of the cell domain, the open
embedding of the cell chart and the open character kernel are passed on
unchanged. For the conjugate data the proof takes the parabolic
`D.conj δ` with the conjugator `D.conjugator δ`, whose representative is
$\delta$ by definition, and the conjugate cell
`C.conj δ` with the homeomorphic group isomorphism `C.conjEquiv δ`. Its
long element is $\delta\,C.\mathrm{long}\,\delta^{-1}$ and it acts by
$n\mapsto \delta n\delta^{-1}$, both by definition, and
`C.measurePreserving_conjEquiv` shows that it carries the measure of $C$ to
the image measure on the conjugate cell. For each nonzero form $\omega$ in
$L$, `PinnedExteriorLine.equation` supplies the two Jacquet values and the
exceptional equation on this same pair of cells.

## The table place: `pinnedExterior`

The statement assumes that the ambient group at the place is even
orthogonal. The proof first transfers this to the residual group: after
rewriting with `P.B.kind` and `P.B.group_eq`, a case analysis on the
possible indices shows that two indices of the same family have the same
kind, and the field `P.p.same` of the presentation places the ambient and
residual indices in the same family. With positive residual degree and
`S.ConnectedLines`, the theorem `residualWhittakerCount` of the module
`Langlands.Endoscopy.Tempered.ResidualWhittakerCount` then gives the
finite dimensionality of the Whittaker functionals of every residual
occurrence and their total dimension two. These are the two counting
clauses of `S.ExteriorCell`. The remaining clauses are the hypotheses of
the statement: the plus-subgroup condition, the splitting, the exterior
involution $\delta$ with its properties, the exterior detector, the bound
`Outer.AtMostOne` on each packet member, the full cells and the smoothness
at each occurrence. Finally, for every class with nontrivial inducing
Whittaker space, the hypothesis supplies a generic realization and the lift
represented by $(1,S.\varepsilon)$ times the realization's Weyl
representative, and `PinnedExterior.equations` turns their pinned
comparisons into the required `ExteriorEquations`.
