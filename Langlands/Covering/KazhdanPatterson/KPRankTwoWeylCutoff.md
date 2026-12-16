# Weyl coefficients of the continuous cutoff

`WeylCutoff` relates a cutoff function to four smooth two-variable Weyl
pairings per inducing vector. It records equality of the two equal-sign
diagonals, an exact large-radius expansion of a summably integrable diagonal,
and convergence of the difference between the normalized integral and the
cutoff to zero. `weylDensity` is the difference of first derivatives of the
equal-sign pairings divided by $i$.

`ExactPairings.weylCutoff` chooses the two Weyl labels on each side of the
convolved family by their actions on the relative line. For these labels
the coefficients are `weylGram` in the given Levi charts. Smoothness follows
from `weylGram_smooth`. The common threshold in `ExactPairings` and the
integrability assertion of `lineGram_truncation` give `DiagonalExpansion`.
The comparison in that same theorem identifies the continuous diagonal on
the canonical height cutoff. The normalization is the central Haar factor
times $4\pi\kappa^2$.

`WeylCutoff.asymptotic` applies the integrated diagonal formula under the
additional `IsPoleNumerator` bounds on the opposite-sign coefficients.
The derivative density is then absolutely integrable across the basis and
the line. After removal of the linear term, the limit is its integral plus
$\pi$ times the sum of the common fixed-parameter values, all divided by
the normalization.
