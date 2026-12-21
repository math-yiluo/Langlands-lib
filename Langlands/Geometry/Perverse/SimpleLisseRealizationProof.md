# From simple perverse objects to irreducible Weil sheaves

`simpleLisseRealization` proves the two assertions of
`SimpleLisseRealizationStatement`.

## From condensed modules to adic sheaves

On any scheme, let $E$ denote `adicSheafEquivCondensedMod` and suppose
$M$ satisfies `IrreducibleLisse`. Its inverse image $E^{-1}M$ is lisse
by local freeness and nonzero by the counit isomorphism $E(E^{-1}M)\simeq M$.
Consider a monomorphism $i:N\to E^{-1}M$ from a lisse adic sheaf. If
$i=0$, cancellation gives $1_N=0$, hence $N$ is zero. Otherwise the
composite of $E(i)$ with the counit is a nonzero monomorphism from the
locally free module $E(N)$ to $M$. Irreducibility of $M$ makes this
composite invertible. Cancelling the counit and reflecting isomorphisms
along $E$ shows that $i$ is invertible. This proves `IrreducibleLisse.adic`.

## Ordinary cohomology of the Weil realization

Now take a smooth irreducible affine of relative dimension $d$, separated
and of finite type over a finite field of characteristic different from
$\ell$. For a simple perverse sheaf $K$ with lisse ordinary cohomology,
`lisseHeart` gives $K\simeq M[d]$ with $M$ irreducible and locally free.
Applying ordinary cohomology in degree $-d$ recovers $M$, so the
corresponding adic cohomology sheaf is $E^{-1}M$.

`weilRealizationHomologySheafIso` identifies the realized cohomology in
that degree with the canonical Weil sheaf of $E^{-1}M$, including its
Frobenius. The first assertion and `lisseRealization` give irreducibility,
which passes across this isomorphism by transporting lisse subobjects.
In particular the sheaf is nonzero. Below $-d$ the ordinary lower bound
on the single complex gives vanishing, and above $-d$ the upper bound
does. The inverse equivalence preserves these zero objects, and
`isZero_homologySheaf_weilRealization_iff` transfers vanishing to the
Weil realization in every such degree.
