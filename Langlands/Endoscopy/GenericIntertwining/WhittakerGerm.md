# Whittaker uniqueness from the central fiber

This analytic lemma supports the use of local coefficients in AGIKMS v3, §§2.1–2.3 and §2.6. It is a derived argument for working with independently continued tests in the compact model. The hypotheses require multiplicity one only for the representation at zero.

`RegularSubgroup` specifies the action of a subgroup on a fixed vector space along a complex parameter. At zero this is the restriction of a representation. On each vector and for each subgroup element the action admits a finite expansion in fixed vectors with coefficients analytic at zero. In `FlatPicture.subgroup` the compact model supplies this data from `RegularAction`. `pull_equivariant` checks the character equation after transport to that model.

Suppose a family \(L_z\) of linear forms is analytic at zero on each fixed vector. Suppose also that on a set accumulating at zero it transforms by the chosen character and vanishes on \(x_0\). The Whittaker space at zero has dimension one and contains a form nonzero on \(x_0\). Then `RegularSubgroup.vanishes` proves that \(L_z(x)\) vanishes near zero for each \(x\). The neighborhood may depend on \(x\).

The proof first uses finite expansions to pass the character equation to zero. Multiplicity one forces \(L_0=0\). The divided difference on each vector extends \(L_z(x)/z\) analytically to zero. Additivity and scalar linearity there follow by continuity from the punctured disk. This new family satisfies the same character and vanishing conditions on the accumulating set. If one evaluation had a nonzero germ, it would have a finite order of vanishing. Induction on that order, dividing the family at each step, would produce a nonzero value at zero, contradicting multiplicity one.

For two families \(L,T\), `proportional` applies this result to
\[
 L_z(x_0)T_z-T_z(x_0)L_z .
\]
The identity theorem gives vanishing on any connected domain of common analyticity containing zero. This is a cross-multiplied equality, so no division at a zero of either test value is involved. The nonzero value on \(x_0\) in the dimension-one hypothesis belongs to a chosen functional on the central fiber.
