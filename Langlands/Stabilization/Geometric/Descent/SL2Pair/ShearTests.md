# Normalizing the block of the quarter turn and shear

Consider the split product \(SL_2\times SL_2\) over \(\mathbb Q\)
with trivial central data. The first coordinate is the quarter turn,
the second the upper shear, and \(S\) contains `essentialPlaces ℚ`.
The connected centralizer model is the norm-one torus for
\(\mathbb Q(i)\) times the second \(SL_2\). This module applies
the Jordan construction of Arthur, *A stable trace formula II.
Global descent formulas*, §1, pp. 11–16, and computes the ordinary
sums of (1.4), (1.8) and §2 (2.8) in the resulting basis. It uses
the measure ratios, central projection and coefficient recursion of
*A stable trace formula I. General expansions*, §1 (1.4),
§2 (2.4)–(2.6) and §7 (7.4).

Write \(e\) for the orbital label of the element. In addition to the
group-theoretic inputs of `SL2Pair`, assume ordinary germ transport,
`RawQuarterTurn`, the ambient raw projection at \(e\) and the model
unipotent raw source. The ordinary measured descent identity at the
distinguished lift is part of `RawQuarterTurn`.

For existence of the basis, `ShearTests` requires the finite vanishing
conditions of `TestSpan` for the full block and a local measured match
at every **other** orbital class of the block. At members of regular
stable classes these matches must already respect the regular
normalization. At singular classes the two initial orbital forms may
differ by a scalar.

`normalize_block` constructs a unique change of scale supported on
the orbital labels of this block, fixing regular labels, that allows
an ordinary Jordan basis assembly. At \(e\), singularity and the raw
matching give a nonzero multiple of the original form equal to the
transported model form. At the other orbital labels, the measured
matches give the multiples by dividing the two orbital ratios and
the measure comparison factor. The span follows from `testSpan_iff`.
Triviality of the local component group makes the transported
unipotent family independent. This forces the same scale at every
covered label in any assembly. Choices of bases elsewhere can vary.

For every assembly, `block_coordinate` identifies the model shear
coordinate with the new orbital label. With `C.EllipticInputs`,
`block_sums` proves admissibility, ordinary and extended ellipticity,
the raw projection and the two coefficient identities. Indeed the
rescaling at \(e\) agrees with the single-vector normalization of
`ShearScale`. The invariant elliptic coefficient transforms by the
inverse of that scalar and is unchanged by subsequent block assembly.
Quasi-split recursion gives the endoscopic identity. Both rational
sums allow arbitrary values away from the distinguished rational
class, where the respective model coefficients are inserted.
