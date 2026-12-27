# Two sections of the ordinary unipotent distribution

The model for the individual ordinary expansions is J. Arthur, *A measure
on the unipotent variety*, Theorem 8.1, p. 1269 and the number field
discussion on p. 1273. For measure ratios and the use of the unit at
additional places see *A stable trace formula I. General expansions*,
§1, (1.4), and §2, pp. 30–34.

Fix an ambient Levi $H$. At each level `SectionExpansion` takes a finite
enumeration of the classes in every $M\le H$ and a bijection $e_M$ from
the series labels to that enumeration. For the orbital ratio $r_x$ the
two required changes of normalization are
$$
c_M(e_M x)=a_M(x)r_x,\qquad
J^H_M(x,f)=r_x I^H_M(e_M x,f).
$$
The ordinary expansion uses $c_M I^H_M$ with Weyl factor
$|W^M_0|/|W^H_0|$. `measured` reindexes each finite sum and applies
the two changes, giving exactly the same expansion with $a_M J^H_M$.

`IntervalIntegrals.Sections` takes the two individual expansion formulas
for a common function on a common test space at each $H$. The underlying
maps from the test spaces at the two levels must agree on $f$ and
$f\otimes t_H$. The enlarged formula applies to all enlarged tests.
Specializing it to this tensor and using the equality of the two test
images gives the required equality of expansions. `Sections.laws` adds
the nonvanishing of the unit orbital integrals via `nonzero_unit` and
converts the splitting law via `splitting_iff`.

`RawFamilies.addedOfBasis` uses the raw family's own levels, transported
by `selected` to its chosen series. It takes every auxiliary scale to be
one. The raw lifting, factorization, restriction and conjugacy measure
results enter as parameters. The construction also needs Hecke
realization, finiteness of local unipotent classes on proper Levis,
spherical support and normalization, product bases and the stable local
weights. It assumes ordinary expansions on the specified tests and
orbital basis splitting on strict inclusions. In particular it leaves
the realization of the common adelic tests, the applicability of the
individual formulas with central character, and the weighted splitting
theorem as separate mathematical inputs.
