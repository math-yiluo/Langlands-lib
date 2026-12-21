# Geometric transfer on finite supported families

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.7(1)–(5) and I.5.8 (pp. 132–138), use a direct sum over elliptic
data. In fixed Haar coordinates the module constructs the sum and the
induction maps in the setting of a [diagram with compatible clopen
cutoffs](LocalKernel.md).

Fix a finite set $S$ in a zero-dimensional Hausdorff parameter space.
`Family` is the product of supported subspaces over the finite type of
elliptic data. Its map `pack` takes $\delta$ to

$$
y\longmapsto\sum_e\delta_e(y_e).
$$

It is injective by testing on a tuple with a single nonzero coordinate.
`range_pack` shows that its range is precisely the annihilator of tuples
vanishing near $S$. One inclusion is termwise. For the other, decompose the
annihilator of a finite intersection as a sum and represent each summand by
a family supported at one index. `familyEquiv` is the resulting linear
equivalence.

For each relevant occurrence, `induce` transposes its restriction.
Compatibility with cutoffs ensures that the resulting form annihilates all
tuples vanishing near $S$, so the inverse equivalence gives a supported
family. `induceIrrelevant` does this for the auxiliary space of an irrelevant
Levi. The formulas `pack_induce` and `pack_induceIrrelevant` express these
maps in the ambient dual.

For a simultaneous map $L$ compatible with the clopen actions, `transferGeom`
is the [sum of restricted transposes](Transpose.md). Its value on a family
is $L^*(\mathrm{pack}(\delta))$. `transferGeom_surjective` follows from
injectivity of $L$. Assuming coverage, finite automorphism images, a finite
equation type and $\mathrm{range}(L)=\mathrm{projected}$,
`transferGeom_kernel` identifies the image of the kernel under `pack` with
the [sum of the three types of relations](Equations.md). The proof uses
`range_pack` and the supported kernel computation of `LocalKernel`.
Injectivity of `pack` makes this an exact description in family coordinates.
The chart realizing the semisimple fibers and the simultaneous map with the
stated properties are inputs to this construction.
