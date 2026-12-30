# Stable regular rows in a centralizer slice

In the noncentral case of (3.5), Arthur, *A stable trace formula III*,
§3, p. 35, uses stable descent for the principal datum. This module
relates the regular arguments on the Levi to the arguments of a germ
on its centralizer. It works with the stable descent equations of
`StableCentralizerSlice.Realizes`, including their own Haar factors.

Let $D$ be the Levi centre of the germ, $A$ the centre at the identity
in the connected centralizer, $P$ a stable slice and $c$ a linear
realization on invariant test quotients. For the Levi placements $L,N$
upstairs and downstairs respectively, `RegularStablePatch` requires

- coverage of the nearby stable rows up to a complex unit, as in `P.Covers`,
- a compact neighbourhood of the parameter of $A$ on which the parameter
  map is continuous and has just that one point above the parameter of $D$,
- common regularity for $N$ whenever the corresponding slice image is
  common regular for $L$, on this neighbourhood.

`of_finite` constructs such a neighbourhood given coverage, eventual
reflection of common regularity and a compact neighbourhood on which the
fibre above the parameter of $D$ is finite. Remove the other points of
that fibre and shrink by a clopen neighbourhood on which regularity is
reflected and continuity holds by the local rows of the slice.

## Lifting the rows

Assume characteristic zero and that regular evaluations for $N$ tend
to the equisingular filter at $A$. Then `exists_lift` gives a single
function $i\mapsto x_i$ on Levi regular indices. On the common regular
locus near $D$ it satisfies

$$
 c^* x_i = \operatorname{stableRow}_M(i)
$$

eventually, and tends to the stable equisingular filter at $A$.

Choose zero for each zero row. For a nonzero row, proportionality to
a row on the slice forces equality of the semisimple parameters. Indeed
a clopen set separating them would cut one row to zero while preserving
the other. The slice image is therefore stably conjugate to the original
index and is common regular. Its preimage $p$ is common regular by the
patch hypothesis. If the original row equals $u$ times the row at the
slice image, take $x_i$ to be the stable row at $p$ multiplied by
$u/P.\mathrm{weight}(p)$. This cancels the factor in the descent equation.

For any open neighbourhood of the lower centre, the complement within
the patch has compact image missing the upper centre. Hence all the
chosen nonzero lifts eventually have parameter in that neighbourhood.
The lower stable rows tend to the stable equisingular filter by
`tendsto_sourceStableRow`. Its support and equisingularity conditions
are submodule conditions, so the variable scalars and the zero lifts
preserve them.

## Stability on the distinguished fibre

`stable_slice_dual` proves that $c^*$ sends each stable distribution
over $A$ into the upper stable dual. On a test in the upper stable kernel,
the descent equations imply that the descended test has zero stable rows
near $A$. Cutting to a sufficiently small clopen neighbourhood puts it
in the lower stable kernel, and the discarded part vanishes as an
ordinary germ at $A$. This argument requires no covering hypothesis.
