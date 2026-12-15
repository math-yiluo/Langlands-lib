# The last factor and integral spans

These lemmas give the algebraic steps of the triangular inversion in Vogan,
*Representations of Real Reductive Lie Groups* (1981), Lemma 6.6.6 and
Proposition 6.6.7(c), printed pp. 414–416. They use the composition series
identity `GKCompositionClassStatement` as a hypothesis. The arguments work
in the Grothendieck group over the integers.

## Removing a simple quotient

For a surjective intertwiner $q:X\to Y$ with $Y$ simple, the top stable
subspace of $Y$ covers zero. Pulling back gives a cover of $\ker q$ by
$X$. Here `kernel_covBy` uses image and inverse image, which are inverse
on the interval above the kernel.

`quotient_mem` takes a composition series from zero to the kernel and appends
$X$. The last factor is isomorphic to $Y$ by the quotient isomorphism.
Isomorphic objects have equal classes by the definition of `ofObject` on
isomorphism classes. Splitting the sum at the last index now gives

$$[X]=\sum_{i<r}[X_{i+1}/X_i]+[Y],\qquad X_r=\ker q.$$

Every $X_{i+1}$ in this sum is proper in $X$, and its projection onto the
factor is a surjective intertwiner. If the class of $X$ and the classes of
all such simple quotients of proper submodules belong to a submodule, then
so does $[Y]$ by subtraction. This works also for an empty initial sum.

The infinitesimal character passes to stable submodules and quotients because
the inclusion and the projection intertwine the enveloping algebra action.
Injectivity and surjectivity, respectively, allow cancellation. On a simple
module, evaluating two scalar actions on a nonzero vector proves uniqueness
of the character.

## From objects to the group

`eq_top_of_irreducibles` first writes every finite-length class as a sum of
simple classes. It then lifts an arbitrary element through the quotient by
Grothendieck relations and expands this lift in the integral basis indexed by
isomorphism classes. Each generator maps to the class of a representative.
Conversely, `finite_expansion` takes a span membership, obtains a finite set
of objects with integer coefficients, and reindexes that set by `Fin n`.
