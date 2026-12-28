# Renormalization in the rational central projection

The inputs are the orbital ratios in Arthur, *A stable trace formula I.
General expansions*, §1, (1.4), and the raw coefficients and projection
in §2, pp. 27–30, (2.4)–(2.6). The application is the choice of
distribution vectors in *A stable trace formula II. Global descent
formulas*, §1, pp. 15–16, for the rational formula (2.8).

For an invariant index \(e\), change the corresponding vector to
\(s_e A_e\) as in `DistributionBasis.rescale`. `InvariantRow.rescale`
keeps the representative, quotient measure and raw scalar, replacing
the measure ratio \(b\) by \(b s_e^{-1}\). `InvariantRow.restore`
starts with an arbitrary row for the new basis and multiplies its ratio
by \(s_e\). The orbital integral identity verifies each change. In
particular the order of the unit stabilizer stays fixed, and the mass
of the row changes by exactly the factor acting on the ratio.

`InvariantExpansion.rescale` and `InvariantExpansion.restore` use
the same finite index type in each direction. The rational pairs
are unchanged, so the outside level, uniqueness and coverage proofs
still apply. Realization of raw scalars and the support condition
also use the same data.

`RawInvariant.rescale_projection` proves equivalence of the projection
hypotheses for the two bases. Given any list for one basis, use the
corresponding list for the other basis. Every mass in this finite sum
has the same change of scale because the label is fixed throughout.
The elliptic coefficient changes by that factor by
`CoefficientFamilies.rescale_aEll`, so cancellation proves the desired
projection in either direction.

When the regular vectors are fixed, `GermTransport.rescale_measure`
also preserves the condition `MatchesMeasure` at any two rational lifts
and any specified unit. The proof rewrites the regular integral condition
on the tests as equality of germs, then uses the unchanged ambient germ.
It does not require equality of the chosen witnesses for regular ratios.
