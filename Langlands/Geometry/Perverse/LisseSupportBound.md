# Reading the middle upper bound on a lisse stratum

`Langlands.Geometry.Perverse.LisseSupportBoundStatement` concerns an irreducible
scheme $X$ of topological Krull dimension $d\in\mathbf N$ over a field and a
bounded constructible complex $K$ with locally free ordinary cohomology
modules over the condensed coefficients of `Basic`. For each integer $n$ it
states the equivalence
$$
  K\in{}^p D^{\le n} \quad\Longleftrightarrow\quad K\in D^{\le n-d},
$$
where the left side means `le ℓ X.left n K` and the right side is the ordinary
upper bound in the ambient derived category.

This is an internal consequence of the support definition. The expected
shift is the dimension of the closure of the generic point, since a nonzero
locally free cohomology sheaf on an irreducible scheme has nonzero generic
fibre. Only the upper bound is addressed here.
