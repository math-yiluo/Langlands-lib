# Agreement of the two coefficient recursions

`Langlands.Stabilization.Geometric.coefficientRange` proves
[`CoefficientRangeStatement`](CoefficientRange.md). It compares the
orbital and elliptic versions of the transfer recursion in J. Arthur,
*A stable trace formula I. General expansions*, §7, equations
(7.1)–(7.4), on a selection $P$ of parts at one fixed finite set of
places $V$. The argument is purely algebraic: it only unfolds the
definitions of `CoefficientFamilies.properSum`,
`CoefficientFamilies.residualCoordinates`,
`CoefficientFamilies.endoscopicCoordinates` and
`CoefficientFamilies.stable`.

## The rank drops along auxiliary data

The private lemma `rank_lt_of_smaller` shows that `H.Smaller G` implies
`H.inductionRank < G.inductionRank`. The rank is
$2\dim + \varepsilon$, where $\dim$ is the derived dimension of the
component at the chosen index `G.nonempty.some` and $\varepsilon$ is $0$ for a quasi-split group and $1$
otherwise. Evaluate `Smaller` at the two components used in the rank.
Either the derived dimension drops strictly, and then
$2d_H + \varepsilon_H \le 2d_H + 1 < 2d_G \le 2d_G + \varepsilon_G$.
Or the dimensions are equal, $H$ is quasi-split and $G$ is not, and
then $2d + 0 < 2d + 1$. The field `smaller` of each auxiliary datum
`C.proper.aux e` therefore gives a strictly smaller rank.

## Agreement on selected parts

The internal claim `agree` proves the three equalities of the first
conjunct by strong induction on $n = $ `G.inductionRank`. The induction
is simultaneous over every group $G$, every coefficient system $C$ over
it and every selected part $p$ with $P(C,p)$.

Fix such $C$ and $p$, and compare the two finitely supported functions
`lowerFibre orbital p` and `lowerFibre elliptic p` at each pair $x$ in
the fibre above $p$. If both lower inputs of $x$ vanish, they agree.
Otherwise the auxiliary hypothesis gives a coefficient system $L$ on the
basis of the auxiliary datum, with $L$ selected at the part of the
auxiliary index, such that both lower inputs are the stable restrictions
`L.stable k` at that index. The auxiliary group has smaller rank, so the
induction hypothesis identifies the residual coordinates of $L$ in the
two ranges on the entire extended basis of that part. Since `stable` is
the restriction of `residualCoordinates` to stable indices, the two lower
inputs of $x$ agree. The argument uses the auxiliary hypothesis only on
the union of the two supports in the fibre.

Equal fibre coefficients give equal `properSum`. Together with the
hypothesis that the invariant inputs agree on $p$, this identifies the
residual coordinates, which are computed from the invariant input and the
proper sum. The endoscopic coordinates are computed from the proper sum
and the residual coordinates, so they agree as well.

## The comparison with a choice of range

Let $k(p)$ choose a range for each part, with $P(C,p)$ whenever
$k(p)$ is the orbital range. At every part, the invariant input, the
endoscopic coordinates and the residual coordinates in the range $k(p)$
equal the elliptic ones: trivially if $k(p)$ is elliptic, and by the
invariant hypothesis and by `agree` if $k(p)$ is orbital. Rewriting
with these three pointwise equalities turns the right-hand side of the
equivalence into the two assertions of
`CoefficientFamilies.EllipticComparison` up to unfolding its definition,
so the equivalence closes by reflexivity. The index sets $\Gamma_{\mathrm{ell}}^E$ and
$\Delta_{\mathrm{ell}}^E$, the admissibility conditions and the exclusion
of $\Delta_{\mathrm{ell}}$ in the quasi-split assertion are unchanged.
