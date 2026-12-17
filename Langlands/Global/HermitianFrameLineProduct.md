# Comparing the measures on two unitary lines

`frameLineProduct` multiplies the pullback of a real similitude slice measure
along the open inclusion of a unitary line by a finite adelic line measure.
`HasFrameLineFactorization` asks that each congruence subgroup of a stable
order at nonzero level have volume equal to the volume of its preimage in
the finite line group times a finite nonzero mass assigned to its multiplier
image. This condition only uses a function of sets of finite ideles.

`HasFrameLineFactorization.line_mass_eq` compares the line for a symmetric
unit and the line for 1 over a simple rational division algebra with an
involution of the second kind. It assumes that each line has the factorization
above with the same function, that the finite similitude Haar measures are
trace compatible at a stable order, and that the real slice Haar measures
have the same trace density scale. Under these assumptions, the two products
assign equal masses to their respective `frameLineDomain` sets.

The proof chooses a basis of the integral skew lattice. Let $w$ denote the
square root of the absolute real trace determinant in the transported basis.
It is positive by nondegeneracy. Scaling the finite measure by $w$ gives
`HasFrameLineNormalization`. The matched levels theorem and
`MatchedFrameLineLevels.line_mass_eq` then give equality with real measures
of density scale $1/w$ on each side. By `IsFrameAdjoint.density_realInclusion`
and uniqueness of exponential density, the pullback of the slice measure of
scale $c$ is $cw$ times this real measure. Moving $w$ to the finite factor
leaves the common scalar $c$ on both products. The comparison does not
construct the factorizations or establish a quotient mass for similitudes.
