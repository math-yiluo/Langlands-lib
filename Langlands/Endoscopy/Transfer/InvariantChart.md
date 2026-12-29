# Ordinary invariant exponential charts

`Langlands.Endoscopy.Transfer.Exponential.InvariantChartStatement` asserts the
existence of an ordinary `Chart` for an affine group scheme locally of finite
type over a nonarchimedean local field of characteristic zero. The base and
the total space are affine, with the affineness of the structure morphism
also explicit. There is no lower bound on the residue characteristic.

The chart is a homeomorphism from a clopen adjoint-invariant neighborhood of
zero in the rational Lie algebra to a clopen conjugation-invariant neighborhood
of the identity in the rational group. It sends zero to the identity, intertwines
the actions and satisfies the matrix exponential series in every algebraic
matrix representation, as specified in `ExponentialOrbital`. Neither neighborhood
is prescribed. In particular this local assertion does not identify the whole
topologically nilpotent and topologically unipotent loci.

The internal construction starts with the generating representation and small
exponential charts of `Langlands.Endoscopy.LieKernel.AmbientExponentialProof`.
Changing the ambient basis preserves generation of the coordinate algebra.
Allow all such changes and impose a smaller closed matrix ball in some basis,
on the differential on the source and on the matrix minus the identity on the
target. `IntegralConjugacyStatement` makes both unions clopen. The small-ball
exponential preserves distance from zero to the identity. The series determines
the image uniquely, and the limit of scaled prime-power differences recovers
the differential from the image in any admissible basis. Thus the local maps
and their inverses agree on overlaps. Naturality under inner automorphisms
gives equivariance. The resulting chart is the input to restriction and lift
in `AuxiliaryLiftStatement` for ordinary endoscopy.
