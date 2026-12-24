# The rational unipotent factor on the global descendant

In the invariant descent formula of Arthur, *A stable trace formula II.
Global descent formulas*, §1, (1.4), the group attached to a class in the
central quotient is the preimage of its neutral centralizer. Fix a rational
lift $s$, a `GlobalDescendant` $E$ identifying this group with the chosen
component of $H$, and a rational Jordan pair $p$ with semisimple part $s$.
`E.factor p` is the unique $y$ with
$$p.\mathrm{element}=s\,\iota_E(y).$$
`unipotent_factor` asserts unipotence in all representations of that
component of $H$. The pair carries the Jordan decomposition upstairs.
The assertion here concerns the existence and uniqueness of the factor
in the indicated subgroup over the number field.

Write $p.\mathrm{element}=sx$ with $x$ unipotent and commuting with $s$.
In the central quotient the image of $x$ defines a rational section of
the full centralizer of the image of $s$. A positive power of this section
lies in the identity component by `IdentityComponent.positivePowerPoint`.
By the preimage description, $x^e$ therefore comes from a rational point of
$H$ for some positive $e$. Apply `PolynomialPowers.interpolate` to the
closed inclusion $\iota_E$ and specialize at $1/e$ to lift $x$ itself.
`PolynomialPowers.of_map` and `PolynomialPowers.unipotent` give unipotence
of the lift. Uniqueness follows by cancellation and injectivity on points.

`InvariantTerm.Rows.complete_of_unipotent` applies this factorization to
`complete_of_factorization`. It assumes the rational component comparison
for the local conjugators and coverage of all unipotent classes by the
rows. The factorization itself uses neither assumption.
