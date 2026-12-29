# The first derived limit and uniqueness of the canonical class

This module proves `LimOneComparisonStatement` and the uniqueness assertion
of Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, Proposition 3.5.2. The comparison uses continuous global
crossed homomorphisms and adelic degree-one cocycles of the two-term
resolution. On either tower the successor difference of a sequence \(z\)
has terms \(z_n/\operatorname{down}(z_{n+1})\).

## Detection

At a fixed level take the cokernel of the map from global crossed
homomorphisms to adelic degree-one cohomology. In `characterObstruction`,
`characterObstruction_of_extension` combines two extension results. If all
the character evaluations vanish, `latticeNormExtension` gives extensions
modulo norms at finite Galois levels. `geometricNormExtension` converts this
family of norm corrections into an exact equivariant extension in geometric
idèle classes. The resulting cokernel class is trivial.

By `cokernelDetection_of_obstruction`, a nonidentity class therefore admits
a character cocycle that stays nonprincipal at every refinement from which
the class lifts. Inflation eventually makes that cocycle principal
(`exists_character_coboundary`). Thus `compatible_eq_one` forces every
compatible sequence of cokernel classes to be trivial, since the tower
covers every refinement.

## Comparison and uniqueness

For injectivity, `injectivity_of_detection` passes the adelic witnesses of a
successor difference to these cokernels. Their images are compatible, so all
the adelic cohomology classes have global lifts. The finite fibres of lifts
carry transition maps twisted by the given global sequence. A compatible
choice gives a global successor difference. For surjectivity the already
proved `limOneSurjectivity` uses compact Hausdorff cokernels to solve the
twisted equations and adjusts representatives by adelic zero-cochains.
`limOneComparison` pairs the two conclusions.

Finally `BandH2.IsCanonical.unique` applies `unique_of_limOneInjectivity`.
The finite images give changes of cocycle at each level. Equality in
`AdelicComplex.H2` supplies a single compatible adelic change, which allows
the differences between successive finite changes to be corrected using
injectivity. This yields equality of the two global classes.
