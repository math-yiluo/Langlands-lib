# Reduction of Hermitian tests over division algebras

`HasLeviFrameTests` asks for a test orbit as in `IsFrameTestOrbit`, with
an additional action by inverse right multiplication by rational units.
The reduction cover uses `frameLeviGenerators`, adjoining that action to
Fourier transformation and rational quadratic modulation. Every positive
dilation followed by real modulation must be the product of a rational
word, a dilation of scale at least one, and an element of a fixed compact
set. Local box domination on the orbit gives uniform bounds on this set.

`hasLeviFrameTests` proves this for a lattice in a finite dimensional
simple rational algebra in which every nonzero element is invertible,
with a second kind involution and invertible distinguished level.
The proof extends the construction of `HermitianPhaseReduction`.
It uses `hasFrameLeviReduction` with the real frequency divided by
$2\pi$. Lift the shear and rotation word by `exists_frameWignerLift`,
then compose it with `frameWignerLevi`. The inverse of the composition
is the rational word in the cover. By Wigner covariance, undoing the
large dilation after applying the composition leaves an element of
`frameWignerBlock` for the bounded residual phase family. Its block
topology gives compactness and the local bound. The transformation laws
follow from evaluation of the test permutations on the initial box test.
