# Polar trace pairing and rational frequencies

For the extended form $Q$ on $D^I\times D\times D$, define `planePolar`
by applying the regular trace to $Q(x,y)+Q(y,x)$. This symmetric bilinear
form is preserved by every isometry. The two scalar extensions, combined
through `splitCharacter`, give `adelicPlanePairing`. In finite dimension
continuity follows by composing the continuous bilinear form
`extendedFrameBilinear` with addition and the regular trace. The character
is trivial on pairs of diagonal vectors by `regularTrace_one_tmul` and
`splitCharacter_diagonal`.

For a finite dimensional simple rational algebra and symmetric unit
coefficients, invariance of the regular trace under the involution reduces
the polar form to twice the trace of $Q(x,y)$. To show nondegeneracy,
test with vectors supported on single coordinates. By
`regularTraceForm_nondegenerate`, the conjugate of each diagonal coordinate
times its coefficient vanishes, as do the conjugates of both plane
coordinates. Cancelling the units gives the zero vector. A nonzero
rational vector therefore pairs nontrivially with a rational test vector.
Scaling that test vector to give polar value $1/2$ and using just its
real component proves `adelicPlanePairing_separating` on nonzero lattice
vectors.

As in `HermitianFrameCoordinates`, nondegeneracy and equality of dimensions
identify the rational space with its linear dual. `planeRow_pairing` writes
the adelic character against a diagonal vector as the standard row
character of the corresponding rational dual coordinates. It expands the
form in `planeBasisOver` and joins the two dot products by `joinAdele_dot`.
