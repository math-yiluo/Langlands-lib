# Propagating the absolute normalization

`orderedCalibration` proves [OrderedCalibrationStatement](OrderedCalibration.md).
Write $D_L$ and $D_G$ for the Levi and ambient reduced factors and
$D'_L$ for the reduced factor of `aligned`. Given any $(x,y)\in R$,
use this witness of nonemptiness to take the initial pair $(x_0,y_0)$
chosen by `calibration`. The adjustment law of
[`Datum.orderedCoefficients`](OrderedCoefficientsProof.md) and cancellation in
the units give
$$
D'_L(x_0)=aD_L(x_0)
  =\frac{D_G(y_0)}{D_L(x_0)}D_L(x_0)=D_G(y_0).
$$

The adjustment preserves the relative bifactor. `Datum.orderedCoefficients`
also supplies the factor laws for $D'_L$ and $D_G$. Apply
[`leviBifactor`](../SimultaneousTransfer/LeviBifactorProof.md) with these
laws, the given root and pairing restrictions and multiplier one. The
pairing restriction compares $(x,y)$ with $(x_0,y_0)$ even when they
belong to different rows. Thus $D'_L(x)=D_G(y)$ throughout $R$.
Since $D'_L(x)=aD_L(x)$, division gives $a=D_G(y)/D_L(x)$ at every
related pair. On an empty relation `calibration` gives one by definition.

`matches_aligned` acts on the Schwartz–Bruhat witness for the
restriction of an arbitrary product-space function $k$. Given a witness
$h$ for the aligned equations at $k$, `Datum.adjust_iff` gives the
original equations at $a^{-1}h$, which represents $a^{-1}k$. Conversely,
multiply a witness for $a^{-1}k$ by $a$. The two scalings cancel on
the restriction and in the equations because $a$ is a unit.

For local solvability, `row_adjust` expands the two
[row sums](../SimultaneousTransfer/MatchingSum.md) using `Factors.row_apply`.
The extended factor scales by $a$ on the matching locus and stays zero
off it. The representatives, component indices, normalized integrals and
twist root are unchanged, so the row scales by $a$. The proof of
`solutions` keeps the same parameter space, source and target maps,
incidence and open neighborhoods. Multiplying each local target test by
$a$ scales its orbital evaluation by the same factor, giving the aligned
local solutions with the original central and torus measures.
