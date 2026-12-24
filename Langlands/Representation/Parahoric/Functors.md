# The two parahoric image functors

In `Langlands.Parahoric`, `S G` abbreviates the Library category `SmoothRep ℂ G`
with carriers in the universe of the group. A `Pair ι` specifies subgroups
`U,V` and proofs that the continuous homomorphism `ι : L →* G` normalizes
both. Use `L.subtype` for a subgroup. Keeping the map explicit also permits
the composite embedding of a smaller Levi and the induced map of quotient
groups. No product, closedness or injectivity hypothesis is needed for
these two definitions. `G` is a compact topological group.

* `Pair.res` is the image of the endomorphism `Pair.ordered` of pullback
  along `ι`, with `Pair.project` the surjection onto that image. The action
  on the subspace is the given action of `L`. `Pair.res_image` identifies
  the image as the values of `e_U` on `V`-fixed vectors, since `avg_range`
  identifies the latter with the range of `e_V`. The image is `U`-fixed by
  `Pair.res_fixed`. `Pair.res_finite` gives finite dimensionality for a
  finite-dimensional input.
* `Pair.ind` uses right translation on `functions ι`, the smooth part of
  Mathlib's `Representation.coind`. Functions satisfy `f(ι(l)g) = l f(g)`.
  `Pair.standard` is obtained by applying `coeff` (the smooth Frobenius
  formula) to evaluation at the identity after `e_U e_V` on the function
  representation. `Pair.ind` is its image. Naturality follows from
  postcomposition commuting with the averages. `Pair.ind_leftV` proves
  left `V`-invariance of all functions in the image.

In the finite case `Pair.project_finite` and `Pair.standard_finite` give
independently usable normalized formulas. On vectors the sum is over
`ρ(u)ρ(v)x`, on functions it is over `f(uvg)`, both divided by `|U||V|`.
In particular the latter operator averages first on the left by `U`,
then on the left by `V`. The `U`-average is a projection onto the space
of functions invariant on the left by `U`. Therefore the image is exactly
the image of the standard intertwiner from that space. Interchanging the
sums in `Pair.standard_finite` leaves the product order unchanged. The
same computation applies at each finite quotient through which a function
factors by `avg_transport`.

These are the function and invariant-vector models immediately after
Definition 2.7, including (2.9), p. 8 of Crisp–Meir–Onn, *A variant of
Harish-Chandra functors*, arXiv v1 (`crisp-meir-onn-1607-04486-v1`, SHA256
`4de74d03cd00c4820952da07639e97b5d0e21ed7149022e0b69ed482ea7307ac`).
Compare Dat, *Finitude pour les représentations lisses de groupes p-adiques*,
arXiv v1, §2.5 and Corollaire 2.6 pp. 6–7 (`dat-math-0607405-v1`, SHA256
`038dcd95dabd0c83a9e1ccd32e179e1f037a65dddbedf652a36cd5e803b6c49b`).
The complex image realization uses no integral idempotent or pro-`p` hypothesis.
