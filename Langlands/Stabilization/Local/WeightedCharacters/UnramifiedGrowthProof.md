# Proof of the growth reduction by descent

`unramifiedGrowth` follows the argument on pp. 1182–1183 of
Mœglin–Waldspurger, vol. 2, X.4.1. It keeps translation invariance along each
Levi space in the induction along with analyticity and weighted integrability.

The private predicate `Growth` bundles these three properties of a function
on $V$ relative to a subspace $A$. `block_growth` proves it for every leaf
value and `step_growth` for one join of the ordinary recursion. Induction on
the tree, generalizing the Levi index, gives it for every character.

At a leaf, constants zero and one satisfy the claims by direct integration and
`weightedL1_one`. In the line case `rankOne_regular` gives analyticity and a
weighted bound on the real coordinate of the line. Compose with the complex
linear form for analyticity. Its imaginary restriction uses the real quotient
map, which kills translations by the Levi subspace. The bound pulls back by
`WeightedL1.comp_surjective`, which allows a larger exponent in the full space.

At a join the finite sum of products is analytic. Both children are invariant
under translations in the parent Levi subspace by the two inclusions. For a
nonzero coefficient, `GMFamily.measureFactor_ne_zero_iff` applied to the
orthogonal complements gives
$A_P^\perp\cap A_Q^\perp=0$, whence $A_P+A_Q=E$. Thus the factors are constant
along subspaces spanning $E$. This is exactly the hypothesis of
`GlobalWeightedCharacter.weightedL1_descent`. It implements the product
integration argument, allowing the two subspaces to have shared central
directions. No bound on a product of arbitrary integrable functions is needed.

Finally `WeightedL1.pairing` produces the continuous linear functional on
Schwartz functions from the exponent obtained by induction.
