# The maximal Levi boundary

`Langlands.Aubert.General.RationalPointFamily.RationalRankOneCancellationStatement`
uses the stratum $t+1=r$, where $r$ is the number of simple relative roots.
This is a relative rank-one question for every ambient rank $r\geq 1$.
The degree-one summands retain all but one simple root. All maximal
standard Levi labels occur, including distinct labels in one association
class.

Let $A$ be `rationalCellDiagram`, let $X$ have finite length and support
rank $t$, and set $Y=A.\mathrm{quotient}(1)(X)$. For any $h$ satisfying
`HasBalancedCellWeights` in `General.RationalCellWeights`, consider an
arrow $f:A^1(Y)\to X$ satisfying `IsTerminalExpansion` of weight $h$ as
in `General.RationalTerminalExpansion`. The assertion is

$$
A^0(Y)\xrightarrow{\partial^0_Y} A^1(Y)\xrightarrow{f} X
\quad\text{has zero composite.}
$$

This is an internal form of the boundary calculation suggested by
`Langlands.CategoryTheory.RankOneBoundaryStatement`. In this degree the
edge signs are all $1$. The statement uses the actual open-cell maps to
specify the restrictions of $f$ and the actual differential of the signed
complex. Its hypotheses do not exclude self-associated Levi subgroups,
singular parameters or nonsplit finite-length objects.
