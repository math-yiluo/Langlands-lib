# Proof of the two-generator criterion for a multicross ring

`multicrossAlgebra` proves `MulticrossAlgebraStatement`.
In the wedge of \(r\) formal discs the residue homomorphism sends a
tuple to its common constant coefficient. This map is surjective,
so its kernel is the maximal ideal of the local ring. The first
coefficients of tuples in that ideal give vectors in \(k^r\). They
respect addition, and multiplication by a tuple acts on these
vectors by its common constant coefficient. Every vector is
realized by a tuple of degree-one monomials. Thus if two elements
generate the maximal ideal, their first coefficient vectors give
a linear surjection \(k^2\to k^r\), so \(r\le 2\).

For two branches, restrict a two-variable series to both coordinate
axes using `MvPowerSeries.killCompl`. The restrictions have the
same constant coefficient. A pair with the same constant coefficient
is obtained by adding the two series lifted to the two-variable
ring and subtracting that constant. If both restrictions vanish,
the coefficient formulas show that the original series is
divisible by each axis variable. More precisely, dividing by the
first variable shifts the coefficients in that direction and
preserves the vanishing of the coefficients with exponent zero
in the second direction. The quotient is therefore divisible by
the second variable. This identifies the kernel as \((uv)\) and
gives the algebra equivalence with `NodeRing`.

`isOrdinaryDoublePoint_of_isMulticross_of_smoothSubcurve` applies
the criterion to a multicross point on a smooth closed subcurve
which is locally cut out by one equation. The subcurve's stalk is
regular of dimension at most one, so its maximal ideal is principal.
The kernel of the surjective stalk map has one generator. That
generator and a lift of a generator of the subcurve's maximal ideal
generate the ambient maximal ideal. Their images generate the
maximal ideal of the completion, where `multicrossAlgebra` applies.

The branch calculation and two-branch presentation are in the Stacks
Project, *Algebraic Curves*, version `ed88ff78`, literature ID
`stacks-project-ed88ff78-algebraic-curves`, SHA-256
`c4e3d4c0fc533a3d46ce07c1bd6ec49f03e02c131da30ed275ada4bc9f82c030`,
equation (16.0.1) and the paragraph following it (tag 0C1U, p. 34),
and Definition 16.2 (tag 0C1W, p. 34).
