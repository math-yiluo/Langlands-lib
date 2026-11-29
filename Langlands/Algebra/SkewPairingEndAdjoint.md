# Adjoint involution of a perfect skew pairing

A perfect skew bilinear pairing identifies a module with its linear dual. Its
adjoint sends an endomorphism to precomposition on the dual, transported back
through this identification. Skew symmetry gives the adjoint formula in the
second variable and makes the adjoint an involution. The formulas for sums
and products give `skewPairingStarRing` on the endomorphism ring. The
transport formula is the adjoint construction in Lan, *Arithmetic
compactifications of PEL-type Shimura varieties*, 14 March 2021 revision,
§1.1.4, printed pp. 24–25.

Let a direct summand be its own annihilator with respect to the pairing. The
adjoint of any projection onto it kills its image by isotropy. The complement
of the adjoint has image in the same summand because it pairs to zero with
that summand. These identities supply the projection hypotheses of
`exists_commuting_complementary_projection` for a self-annihilating Hodge
summand. The deformation setting for this application is described by
Lan, Corollary 2.2.4.8 and Proposition 2.2.4.9, printed pp. 157–159.
