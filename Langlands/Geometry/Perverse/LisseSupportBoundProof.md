# Generic fibre test for the lisse support bound

`Langlands.Geometry.Perverse.lisseSupportBound` proves
`LisseSupportBoundStatement`: on an irreducible scheme $X$ over a field with
$\dim X=d$, a bounded constructible complex $K$ whose ordinary cohomology
sheaves are all locally free satisfies `le ℓ X n K` exactly when $K$ has
ordinary degrees at most $n-d$.

## The generic fibre detects a lisse sheaf

`Langlands.Geometry.Perverse.isZero_of_generic_fiber` shows that a locally
free module $M$ on an irreducible scheme over a field vanishes as soon as its
geometric fibre at the generic point $\eta$ vanishes. By `isZero_fiber_iff`
the vanishing of that fibre means that $\eta$ lies in the stalk zero locus.
A locally free module is locally finitely presented, and for such a module
`mem_stalkZeroLocus_iff_fiberRankFun_eq_zero` identifies the stalk zero locus
with the locus where the fibre rank is zero. The fibre rank of a locally
finitely presented module is constant along specializations
(`fiberRankFun_eq_of_specializes`), and every point of $X$ is a
specialization of $\eta$. So the fibre rank is zero everywhere, every point
lies in the stalk zero locus, and `isZero_of_locallyPresented` gives $M=0$.

## The two directions

Suppose `le ℓ X n K` and let $i>n-d$. Apply the previous paragraph to the
locally free sheaf $\mathcal H^iK$. If its fibre at $\eta$ were nonzero, the
definition of `le` would give $i\le n$ and
$\dim\overline{\{\eta\}}\le n-i$. Since $\overline{\{\eta\}}=X$
(`genericPoint_closure`) and the Krull dimension of the whole space as a
subspace is that of $X$, this says $d\le n-i$, contradicting $i>n-d$. Thus
$\mathcal H^iK=0$ for all $i>n-d$, which is the ordinary bound.

The converse uses only $\dim X\le d$ and no lissity: it is
`le_of_ordinary` of `Langlands.Geometry.Perverse.OrdinaryBoundsProof`, which
bounds the dimension of every point closure by $d$.
