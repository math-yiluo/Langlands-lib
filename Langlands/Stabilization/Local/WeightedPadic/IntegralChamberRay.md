# Integral rays of projected local heights

Let $T$ be a maximal split torus in a connected reductive group $G$.
For a central real vector $x$ suppose each character of $G$ evaluates
on $x$ in $c\mathbb Z$ after restriction to $T$, for some nonzero real
$c$. Then `integral_ray_of_central` finds a positive integer $k$ and a
cocharacter $\xi$ of $T$ with
$$
c\otimes\xi=kx.
$$
This applies even when $x=0$.

Choose a rational linear functional on the reals sending $c$ to $1$.
`clear_evaluations` applies this functional to the coefficients of $x$
and clears denominators. For a pure tensor one uses the numerator and
denominator of the image of its coefficient. For a sum one multiplies
the two denominators and adds the correspondingly scaled cocharacters.
The resulting equality holds simultaneously on every torus character.
In particular $c\otimes\xi$ and $kx$ agree on every character evaluating
on $x$ in $c\mathbb Z$. The relative roots have value zero, so both
vectors are central. The restricted characters agree by hypothesis and
separate central vectors by `centralApartmentPairing`.

`FixedCentralProjection.height` sends a rational point to the projection
of its local height functional in the fixed central apartment.
`FixedCentralProjection.integral_ray` takes $c=\log q$ for the residue
cardinality $q$. Multiply the projected local height by the positive
period in `FixedCentralProjection.average`. Its restriction evaluations
are now sums of local heights of characters. By additivity these are
heights of orbit sums, hence integral multiples of $\log q$ by
`rationalNormLogarithm_eq_intValuation`. The period is absorbed into $k$.

Finally `central_fixed_of_tmul` converts centrality and fixedness of a
nonzero scalar times an integral cocharacter into centrality and
fixedness of the corresponding group morphism. Vanishing of the root
pairings gives `rootAnnihilatorCentrality`. Perfection of the split
torus pairing recovers fixedness on the lattice, and centrality removes
the inner correction to the torus action.
