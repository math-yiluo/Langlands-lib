# Regular orbits of the even special orthogonal group

Take a nonarchimedean local field $F$ of characteristic zero, a unit
$d\in F^\times$, and the form $H^m\perp\langle 2,-2d\rangle$. Consider
nilpotent Lie algebra matrices $W$ with $W^{2m}\ne0$. Fix such a matrix
$X$ satisfying `EvenNegative`, the condition of having all negative
simple coefficients nonzero in the split coordinates and no other terms.

`EvenRepresentativesStatement` gives a finite indexed family $Z$ of such
matrices satisfying `EvenNegative`, with a specified entry equal to $X$.
A matrix belongs to the indicated nilpotent locus if and only if it
belongs to exactly one of the rational determinant-one orbits of $Z$.
This includes $m=0$, with the empty list of simple roots.

The family supplies rational orbit indices for the regular terms in
AGIKMS D.1.2 and D.3. Fixing the entry $X$ allows one to retain the
normalization attached to that matrix.
