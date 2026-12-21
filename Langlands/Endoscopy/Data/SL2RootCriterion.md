# The ordinary root test on a maximal torus of SL₂

Let $E/F$ be quadratic in characteristic zero, let $K$ be a separable
closure of $F$ and fix $\tau:E\to K$ over $F$. Write $H$ for the norm-one
torus. Let $T$ be the maximal torus of $\mathrm{SL}_{2,F}$ in a choice
`a : AlgebraicFundamentalGroup.Choice` and suppose given an $F$-isomorphism
$i:T\to H$. The elliptic datum uses a continuous homomorphism from a
topological group $W$ to $\mathrm{Gal}(K/F)$ with dense image.

For a finite reduced root datum $P$ of the inclusion
$T_K\to\mathrm{SL}_{2,K}$, `quadraticRootNorm` is
`TransferFactor.dualRootValue` at the point $s_T$ of
`quadraticMatchedTorus`. On a geometric root $\alpha$ it is
$s_T(\alpha^\vee)$. The map in the other direction, $i^{-1}:H\to T$,
is used to pull back the roots in `TransferFactor.rootFinsetFrom`.

`quadratic_rootCriterion` proves the root hypothesis of
`TransferFactor.MWRootComparisonStatement` for these choices. For every
$\alpha\in R(T_K,\mathrm{SL}_{2,K})$,
$$
s_T(\alpha^\vee)=1\quad\Longleftrightarrow\quad
\alpha\circ i_K^{-1}\in R(H_K,H_K).
$$
Both sides are false. In fact `quadraticRootNorm_eq_neg_one` gives
$s_T(\alpha^\vee)=-1$ and `quadratic_rootFinsetFrom` gives the empty
set of contributing endoscopic roots.

## Proof

The torus splits over the separable closure and stays maximal there.
`SpecialLinear.isSimplyConnected` and `isSimplyConnectedFieldExtension`
give simple connectedness over $K$. The integral coroot criterion
`splitSimplyConnectedCorootSpanIndependent` gives full coroot span.
The calculation `quadratic_dualRootValue` in
`Langlands.Endoscopy.Data.SL2RootValue` now applies to each root.
On the other side, `roots_eq_empty_of_isCommMonObj` applies to the
identity inclusion of the split torus $H_K$. Filtering the ambient roots
by membership in that empty root set yields the empty finset.
Finally `exists_quadratic_rootCriterion` uses `rootDatumExistence` to
produce such a finite reduced datum on the given torus.

## Sources and scope

This is a specialization of the ordinary dual norm condition in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.2.2, pp. 32–33, to the datum of Kaletha, *Lectures on the
Stable Trace Formula with Emphasis on SL₂*, Examples 3.14 and 3.37.
The criterion uses the actual root sets of the group schemes. It assumes
the isomorphism $i$ and does not construct matching regular elements,
$a$-data or $\chi$-data.
