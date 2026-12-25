# From pinned comparisons to the ordinary equations on one cell

`Langlands.Endoscopy.Tempered.pinnedCell` proves
`Langlands.Endoscopy.Tempered.PinnedCellStatement` (module
`Langlands.Endoscopy.Tempered.PinnedCellStatement`): for a table place
and a signed source with connected residual multiplicity one
(`ConnectedLines`), the full Bruhat cells (`Cells`) for the parabolic,
smooth inducing representations, and, for every inducing class with a
nonzero `(S.A × S.N₀, character S.α S.ξ)`-functional, a realization and
shifted lift whose normalized operator satisfies `PinnedCell` on one
fixed Jacquet cell, the signed source satisfies `CommonCell`.

The proof is a reduction. Its two external inputs are the rank-one
comparison `PairAssembly.PinnedLine.whittaker` (module
`Langlands.Endoscopy.GenericIntertwining.PinnedApplication`) and Bruhat
Whittaker heredity `Langlands.Whittaker.bruhatHeredity` (module
`Langlands.Representation.Whittaker.BruhatHeredityProof`, proving
`BruhatHeredityStatement`). The remaining arguments are finite linear
algebra and unpacking of the hypotheses.

## Residual multiplicities

`Splitting.finiteFunctionals` concerns a `Splitting` of a representation
$\pi$: a finite family of admissible irreducible summands $\pi_b$ with
intertwining inclusions $i_b$ and projections $p_b$ such that
$\sum_b i_b p_b v = v$. If every summand has at most one
`(U, χ)`-functional up to scalars (`Outer.AtMostOne`, that is, its space
of functionals is zero or a line), then the space of `(U, χ)`-functionals
on $\pi$ is finite dimensional. The proof sends $\ell$ to
$(\ell\circ i_b)_b$, a linear map into the finite product of the summand
spaces built from `functionalsComap`. Each factor is finite dimensional
(dimension zero or one), hence so is the product. The map is injective:
if $\ell\circ i_b=\eta\circ i_b$ for all $b$, then
$\ell(v)=\sum_b \ell(i_b p_b v)=\sum_b \eta(i_b p_b v)=\eta(v)$. Repeated
or equivalent summands cause no difficulty, because only injectivity is
used.

`TablePlace.SignedSource.ConnectedLines.finite` shows that every
residual Whittaker space `functionals S.N₀ S.ξ (residualPart P b)` is
finite dimensional.

- If the residual group is trivial, every vector is fixed by the whole
  group, which is an open subgroup. Admissibility of the packet member
  makes this fixed space, hence the representation space, finite
  dimensional, and the functionals form a subspace of its finite
  dimensional dual (private lemma `finiteOnPoint`). This case contains
  the zero-dimensional endpoint, where `ConnectedLines` gives no
  information.
- Otherwise the residual data `S.residual` of the signed source cannot
  be in its trivial-endpoint branch, where the residual index is the
  split even index of degree zero and the residual group is therefore a
  subsingleton. So the source provides `S.N₀` inside the identity
  component $H$ (`residualGroup`) and, through its `ResidualSelection`, a
  splitting of each residual representation restricted to $H$. The retractions show that
  the inclusions are injective, so `ConnectedLines` applies to every
  summand, and `Splitting.finiteFunctionals` gives finite dimension for
  the restriction to $H$ with the character transported along
  `Subgroup.subgroupOfEquivOfLe`. A functional for the full
  representation is the same linear form for the restriction, which
  embeds the full space into the restricted one (private lemma
  `finiteOnRestriction`), and finite dimension follows.

## Pinned lines and the cell equations

`PinnedCell.equations` turns `PinnedCell` into `CellEquations` for the
same subgroup, character, parabolic, lift, representation, operator and
space of inducing functionals. Smoothness, closedness of the parabolic
and the cell `C` with its geometric properties are kept unchanged. For a
nonzero inducing functional $\omega$, the hypothesis provides a
continuation `y : w.LineEvaluations π J R` along a line together with the
pinned rank-one data. After identifying the subgroup, the character, the
cell, the functional, the representation $\pi(0)=\tau$ and the operator
$R(0)=T$ recorded by `y`, the two functionals are $\Omega(0)$ and
$\Omega_w(0)$. The source continuation of `y` gives the first
`JacquetValue`, and the second is part of the hypothesis. The pinned
comparison `PairAssembly.PinnedLine.whittaker`, applied to the root
decomposition, the transport of weights, the enumeration of inversions,
the point of evaluation and the rescaling of $J$ to $R$ near zero, gives
the Whittaker equation `w.WhittakerEquation τ T (Ω 0) (Ω_w 0)`. All these
values are taken on the fixed cell `C`, so one cell serves every
functional.

## Assembly

`pinnedCell` keeps the hypotheses `Cells` and smoothness, which are the
first two components of `CommonCell`, and takes residual finiteness
from `ConnectedLines.finite`. For an inducing class `c` with a nonzero
`(U, χ)`-functional on the induced representation `P.R.ind P.p c`, write
`c` through an occurrence `b`. The private lemma `cellsNontrivial` unpacks
`Cells` into the hypotheses of `bruhatHeredity`, whose linear
equivalence between the Levi Whittaker space and the Whittaker space of
the normalized induction carries nontriviality from the induced space to
`functionals (S.A.prod S.N₀) (character S.α S.ξ) (P.inducingAt b)`. The
hypothesis of the statement then gives the realization `Z`, the shifted
lift `u` with its prescribed representative, and `PinnedCell` for the
normalized operator, and `PinnedCell.equations` turns the latter into
the required `CellEquations`.
