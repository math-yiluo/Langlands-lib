# Comparing linear lifts along a weak equivalence class

`kpWeakLinearLiftUniqueness` first absorbs the determinant twist that witnesses
weak equivalence. Its kernel is open and contains the preimage of the
determinant-power subgroup. Hence `IsKPCharacterLift.twist_of_determinantPower`
preserves the first lift relation. The resulting genuine representation is
isomorphic to the second one, so the two character values on a corrected star
image coincide by equivariance.

The calculation adapts `KPEllipticLiftComparison`. Take a regular elliptic $x$
whose $n$-th power is regular semisimple and whose root-sum discriminant is
nonzero. All solutions of $t^n=x^n$ have the form $t=\zeta x$ with
$\zeta\in\mu_n(F)$. The diagonal cocycle formula gives the hypothesis of
`EllipticStar.star_scalar`, so the star ratio in every summand is one.
The Weyl discriminant is unchanged under scalar multiplication. Each linear
character is constant on this fibre by its own scalar character restriction.
Thus on each side the sum is the fibre cardinality times the discriminant
factor times the value at $x$. Cancelling the nonzero common factors identifies
the two values.

As in `KPCharacterLiftLinearUniquenessProof`, local constancy and
`EllipticStar.exists_regular_power` extend this agreement to equality of the
character distributions on elliptically supported tests. Finally
`ellipticDiscreteTraceSeparation` for a singleton family gives the equivalence
of the essentially square-integrable representations.
