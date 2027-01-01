# Comparing the ambient Killing forms on simply connected covers

`kottwitzKillingCovers` proves `KottwitzKillingCoversStatement`. Write
$f:A\to G$ and $g:B\to H$ for the two maps, with $A$ quasi-split and $B$
anisotropic. The given inner comparison $\psi:A\to B$ and the ambient
comparison $\varphi:G\to H$ satisfy $g\psi=\varphi f$ over a finite
Galois extension. Work over an algebraic closure $\Omega$ containing this
extension via a chosen embedding.

## The two products

Use `IsSimplyConnected.nonempty_almostSimpleProduct` for $B$. Each
factor is a closed subgroup, so a split torus in it would also embed as
a closed subgroup of $B$. Thus each factor is anisotropic.

For a factor $P_t$, the lemma `factor` uses `localAnisotropicLie` to
identify $P_t$ with the Weil restriction $D_t$ of the norm-one group of
a central division algebra of reduced degree $n_t$ over a finite extension.
Use the same field and the matrix algebra of size $n_t$ to form $C_t$.
By `weilMatrixNormOneRank`, this is quasi-split of split rank
$r_t=n_t-1$. The lemma `kottwitzKillingWeil` gives an inner comparison
$e_t:D_t\to C_t$ over $\Omega$ together with the comparison of ambient
Killing forms for any compatible maps of the two factors.

Set $C=\prod_t C_t$ and $D=\prod_t D_t$. The individual identifications
give $s:D\simeq B$. By `quasiSplitPiRank`, $C$ is quasi-split of split
rank $\sum_t r_t$, also for an empty family. The product $e$ of the $e_t$
is inner by `KottwitzCoverComparison.inner_product`.

## Matching the ambient maps

In `align_ambient` the comparison $\theta=\psi^{-1}s e^{-1}:C\to A$
is inner. Apply `geometric_alignment` to get a rational isomorphism
$l:C\simeq A$ equal to $\theta\circ\mathrm{Int}(c)$ over $\Omega$.
Put $d=\theta(c)$. On every test over $\Omega$ we have

$$
f l e = \mathrm{Int}(f(d))\,\varphi^{-1}g s .
$$

Indeed $\theta e=\psi^{-1}s$ and $f\psi^{-1}=\varphi^{-1}g$.
Use the right side's comparison $\mathrm{Int}(f(d))\varphi^{-1}$ for all
factors. By `product_inclusion` the same identity restricts to the required
square for $e_t$. The differential of $C_t\to C\to A$ is injective since
projection after $l^{-1}$ is a retraction. `injective_factor` combines
this with the assumed injectivity for $f$ on dual-number kernels.

The matching square now gives `TraceDecomposition` of index $r_t$ for
the actual restrictions of the Killing forms of $G,H$. Transporting the
rank calculation along $l$ and commuting the natural number cast with the
finite sum finishes the rank assertion.
