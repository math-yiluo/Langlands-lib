# Simultaneous bases from positive complex root charts

`SmoothModel.RootBases.ComplexRayCharts S` is a geometric condition on the
positive directions of the original chamber. For each such direction it
requires a homomorphism from $\mathrm{SL}_2(\mathbb C)$ with a topologically
embedded upper parameter, upper and lower ranges equal to the exponential
sets of the two ray spaces, compact Weyl element, and positive diagonal
$\exp(t H)$ for some split vector $H$. No bases are specified.

## A ray contains a single root

`RootImages.ray_eval` applies to a real or complex chart. It uses the upper
image equality and the split diagonal. If $\beta$ is a positive root on the
ray, choose a nonzero vector in its root space and exponentiate in the
nilradical. Conjugation by the diagonal at $t=(\log 2)/2$ squares this
exponential by the root action in $\mathrm{SL}_2$. The nilradical
exponential homeomorphism identifies the resulting adjoint action on the
vector with multiplication by two. Taking logs in
$\exp(t\beta(H))=2$ gives $\beta(H)=2$. This adapts the diagonal test of
`SplitRadical.eval` to a ray within a larger nilradical.

`RootImages.ray_eq_root` uses that every other root with the same normalized
direction is also positive. Evaluating the normalized directions on $H$
now gives equal normalizing factors, so the roots themselves agree. The
sum of root spaces on the ray is therefore just this root space.

## Choosing the bases

The upper coordinate takes values in the nilradical subgroup. Its
logarithm is real linear by `Wall.radicalPlane`. Injectivity follows from
the upper embedding, and surjectivity onto the root space follows by
exponentiating an arbitrary root vector and using the upper range equality.
Thus each positive root space receives a basis from $1,i$ in $\mathbb C$.
Independence of distinct root spaces shows that selecting all basis vectors
in this space recovers exactly this basis. Reindexing leaves its range
unchanged.

`ComplexRayCharts.exists_bases` chooses these bases simultaneously, uses an
arbitrary basis on the weight-zero subspace, and applies `RootBases.paired`
to take Cartan partners on negative roots. The positive bases are preserved.
`complexRayBases_of_positive` gives `ComplexRayBases` on all directions.
