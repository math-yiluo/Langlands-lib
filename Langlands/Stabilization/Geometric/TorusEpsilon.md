# The torus epsilon map on the two-place space

This specializes the construction of Arthur, *A stable trace formula
III*, §3, (3.10)–(3.12), to a single-component torus as target. Use a
regular normalization of the orbital vectors as in *A stable trace
formula I*, §1, (1.4) and (1.6). All test functions on the target are
evaluated on its central height domain.

## Product normalization

`onOrbits` restricts the localization of global arguments to the
ordinary orbital classes. For each class $c$, `TorusFactors` requires a
lift $x$ and units $b_i$ whose product is the conversion factor $b_x$
from evaluation at $x$ to the chosen orbital coordinate. At the local
index of $c$, the local orbital functional on a factor must be $b_i$
times evaluation at the corresponding lift. At the distinguished place
this is required only for compact factors.

`torus_compact` multiplies these equalities and uses the torus evaluation
formula. The compact replacement theorem for `HeightDomainProducts`
then gives factorization for all the products in that family.
`torusLifts` uses this calculation together with local ordinary and
weighted quotient coordinates preserving cuspidality. These conditions
are one way to supply the ordinary-class local lifts used below.

## Existence and uniqueness

Take a product evaluation on the source, the two-place cuspidality
condition $C$, the local zero spaces $J$, and local lifts at the ordinary
classes. `torus_mem` uses the image of the cuspidal product span to
obtain a representative. Its value at $x$ is forced by the coordinate
of the class $c_x$ and the inverse of $b_x$.

Thus `torusTest` is a linear map from the two-place intersection with
the zero space to the actual test space of the torus. It is defined by
reconstruction from the localized transform. `torusTest_product` gives
its value on a generating product $f$ as
$$
 b_x^{-1}\sum_{v\in s}
     a_v(f_v)(\gamma_v)\prod_{i\ne v} b_i(f_i)(\gamma_i),
 \qquad \gamma=\operatorname{loc}(d_{c_x}).
$$
Here $a_v$ and $b_i(\cdot)$ denote the distinguished and ordinary maps
in the epsilon data, and $d_{c_x}$ denotes the ordinary basis index.
`torusTest_cuspidal` proves membership in the cuspidal product span.
`torusTest_apply` and `torusTest_unique` characterize the test by its
ordinary coordinates. No prescription on nonorbital basis vectors is
needed for this characterization.
