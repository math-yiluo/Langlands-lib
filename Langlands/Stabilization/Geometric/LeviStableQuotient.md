# The stable quotient seen by measured sums

Arthur, *A stable trace formula III*, §3, pp. 39–41, evaluates the
functions of (3.11)–(3.12′) at stable arguments. This module shows how
the regular stable sums determine these evaluations, even at singular
stable arguments, on the common domain of the measured and geometric
tests. The hypothesis on the distribution basis is `RegularNormalization`.

`commonTests` consists of the functions in `fullSpace` whose restrictions
to the central height domain belong to the specified geometric test
space $T$. There are two linear maps on this space.

* `stableClass` restricts the function and takes its class modulo
  `stablyNull`.
* `measuredSums` computes all the normalized regular sums of
  `LeviRegularFactors` on the measured class of the restriction.

The maps have the same kernel by `factorSums_kernel`. For linear maps
$p,q$ with equal kernels, the map $p(x)\mapsto q(x)$ is a linear
equivalence of their images. The proof factors through the quotient
by the kernel of $p$, then proves injectivity by applying the reverse
kernel inclusion to differences. This gives `stableEquiv` and its
formula on representatives.

By definition every member of the stable subset of the endoscopic
basis annihilates `stablyNull`. Factoring its evaluation through this
quotient and composing with `stableEquiv` gives `stableCoordinates`.
The evaluation formula on representatives uniquely specifies this
linear map on the image of `measuredSums`.

If all combinations are admissible and the measure ratios are a
common scalar times products of local ratios on each stable class,
`diagonalValues_apply` recovers the same sums by reading the diagonal
of the finite row quotient and dividing by the common scalars.
`stableCoordinates_of_rows` then applies the evaluation formula.
Only this last use of diagonal rows needs the two additional hypotheses.
The construction gives no expansion of a prescribed singular basis
element as a product of local distributions.
