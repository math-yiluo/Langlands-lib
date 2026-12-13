# Infinitesimal induction from bifinite coefficient bounds

`connectedBifiniteInductionReduction` proves the implication in
`ConnectedBifiniteInductionReductionStatement`. The three hypotheses are
coefficient asymptotics, the ordinary nilradical quotient theorem and
realization by discrete series under the strict minimal exponent criterion.
The conclusion is the infinitesimal embedding in the connected case with
zero group equal to the whole group. The original Hilbert norm is arbitrary.

## Proof

Connectedness gives inner type. The canonical Harish-Chandra module is
irreducible and admissible. Choose a minimal parabolic and apply the
nilradical quotient hypothesis to get finite-dimensional nonzero ordinary
coinvariants.

Suppose a normalized ordinary exponent is negative somewhere on the closed
chamber. Apply `growing_dual_of_negative` from `BifiniteExtremalFace`.
The tempered realization it needs on each zero Levi follows from
`temperedRealizationFromDiscreteSeriesInputs` using the nilradical and
strict realization hypotheses and temperedness of unitary induction.
This produces a parabolic coinvariant map with strictly growing Hermitian
dual parameter. Frobenius reciprocity gives an injective infinitesimal
intertwiner into normalized induction. But `intertwiner_eq_zero` from
`BifiniteInductionObstruction` forces it to vanish. That argument uses the
bifinite coefficient bounds via `BifiniteCoefficientTransfer` and the
asymptotics hypothesis via `BifiniteRayDecay`. This contradicts
nontriviality of the source.

Thus all normalized ordinary exponents are nonnegative on the closed
chamber. As in `TemperedRealizationFromDiscreteSeriesInputs`, take the
imaginary face quotient. Its irreducible zero Levi module is admissible
by central character admissibility and satisfies the strict criterion.
Realize it by a discrete series in the original carrier universe. Its
unitarity on the entire zero Levi follows from equality with its zero
group. Composing the quotient map with the realization and applying
Frobenius reciprocity again gives the required nonzero intertwiner at the
imaginary parameter.

## Mathematical context

The conclusion corresponds to Knapp, *Representation Theory of Semisimple
Groups* (1986), Theorem 8.53(a) to (c), printed p. 260, with the coefficient
and compact-centre conventions on printed pp. 215 and 226. The face argument
and leading coefficient limit follow Borel–Wallach, *Continuous Cohomology,
Discrete Subgroups, and Representations of Reductive Groups*, second edition
(2000), IV.3.4–3.5 and IV.4.4(1), printed pp. 82–84.
