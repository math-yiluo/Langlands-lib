# Rank-one thresholds at fixed infinitesimal character

Let $H$ be a split Cartan subalgebra of a finite-dimensional complex Lie algebra
with central radical, and $W$ its absolute Weyl group. For each label $i$ in a
finite set $I$, take an affine line $x_i+t v_i$ in the dual of $H$ with
$v_i\ne 0$, and a complex threshold $q_i$.

`RankOneCentralChannelsStatement` asserts that there is a set $A$ of at most
$2|W||I|^2$ complex numbers with the following property. Suppose $t\notin A$,
$q_i-t^2=q_j-u^2$, and $x_i+t v_i$ and $x_j+u v_j$ are Harish-Chandra
parameters of the same infinitesimal character. Then $q_i=q_j$ and $u=\pm t$.
The exclusion concerns only $t$.

This is an internal comparison for the discrete spectral count in a rank-one
radial variable. It combines the Weyl orbit description of infinitesimal
characters with the quadratic dependence of the radial eigenvalue on the rate.
It applies to any finite list of lines and thresholds. Constructing such a list
from constant terms is a separate step.
