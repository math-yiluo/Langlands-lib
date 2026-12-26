# Regular comparison by restriction from an untwisted model

`RegularRestrictionStatement` isolates the implication in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.2.9, pp. 341–343. In the application $X$ is the quasi-split
inner space and $H$ the untwisted group of III.2. The statement works on
invariant test quotients with the measures of the given comparison inputs.
It separates the restriction calculations from the construction of $H$.

## Parameters and coefficients

For each Levi datum take its corresponding datum on the other side. In
`ParameterRestriction`, the ambient parameters are in bijection, after
retaining the elliptic representatives. For every matched pair,
`MatchedCenters` identifies the kernels of the two center quotient maps.
Each `CenterPresentation` records subgroups in a common torus, the
surjectivity condition, and the identification of the two relative indices
with the corresponding matrix indices. The torus can differ between the
two presentations.

The normalization throughout is the ratio $c_M/c_G$ of II.1.12,
pp. 229–231. In the presentation by the surjective map of II.1.12(1),
$c_G=|\ker|c_M$, so the factor is the **reciprocal** of the kernel order.
The description by the kernel order just after III.2.9(2) on p. 342
omits this inversion. Equality (2) holds for the reciprocal orders as
well. The parameters here have nonzero matrix indices.

## Restriction hypotheses and conclusions

The set `good` specifies the stable geometric inputs at which the Levi
transfer commutes with restriction by duality and the stable comparison
of III.2.8(i) applies. The ambient square on tests is the compatibility
of transfer and restriction in III.2.5. `RegularRestriction.span`
requires the images of these inputs to span a space containing all
distributions with strongly ambient-regular support. This formulation
allows linear combinations of transfers. The selection of the inputs,
including the relevant data and the regularity needed for the comparison,
is a geometric hypothesis. There is no assertion of unconditional
inclusion of matching pairs from a Levi.

The conclusions are equality of the parameter factors, compatibility of
the endoscopic integrals on the regular subspace, and the transfer of
regular comparison from $H$ to $X$. For the last implication the
restriction of tests is surjective, its Levi transpose preserves regular
support, and the ordinary integrals satisfy III.2.7. `HasRegularModel`
includes trivial twists on the model and its Levi, the trivial Weil class
on the model, and the untwisted regular assertion recalled in III.1.1(1),
p. 314. Proving that assertion and realizing the specified geometric
restriction data are separate obligations.
