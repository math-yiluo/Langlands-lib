# The split spectrum for the Harris Witt factor

The distinguished matrix entry, expressed in Witt coordinates, gives a
projection from the Harris Lie algebra to the rank-one matrix Lie
algebra. Subtracting the Witt inclusion of this projection leaves a
matrix family whose distinguished entry is zero. Its bracket with the
Witt factor vanishes entrywise, and the scalar coordinate has zero
bracket. Thus `harrisWittCenterMap` sends the enveloping center of the
distinguished matrix factor into the full Harris enveloping center.
Suppose each element of the full Harris enveloping center acts by the
same scalar on two modules. The restricted enveloping actions agree
with composition by the inclusion on generators, so the center map
gives the same scalar action on their Witt restrictions.

The positive Witt Lie algebra is the image of the model positive Lie
algebra under the Witt inclusion. Its equivalence with the model
identifies each operator image in their action spans. Assume that the
first module has finite-dimensional positive Witt coinvariants and the
comparison module is nonzero and finite-dimensional. The identification
gives a finite-dimensional model coinvariant quotient for the first
module. With the common scalar central action, the matrix split spectrum
theorem gives \(\operatorname{Re}\delta \ne r+1\) for every eigenvalue
\(\delta\) of `positiveCoinvariantSplit` on that model quotient when the
group has signature \((r+1,1)\).
