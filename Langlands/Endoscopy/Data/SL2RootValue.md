# The dual root value for the elliptic SL₂ datum

Let $E/F$ be quadratic in characteristic zero and let $K$ be a separable
closure of $F$. Write $H$ for the norm-one torus of $E/F$. Choose a
maximal torus $T$ as part of `AlgebraicFundamentalGroup.Choice` and an
$F$-isomorphism $i:T\to H$. The endoscopic datum uses a continuous
homomorphism $W\to\mathrm{Gal}(K/F)$ with dense image.

The element $s_T$ is the element of `quadraticMatchedTorus` obtained
from Kaletha's SL₂ example in *Lectures on the Stable Trace Formula
with Emphasis on SL₂*, Examples 3.14 and 3.37. The following calculation
specializes the untwisted dual norm of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 1, I.2.2, pp. 32–33, to this
element. It uses the convention `TransferFactor.dualRootValue` in
`Langlands.Endoscopy.TransferFactor.MWRoot`.

## The coordinate and the sign

For an embedding $\tau:E\to K$ over $F$, `matchedCoordinate` is the
additive isomorphism $c_\tau:X_*(T_K)\to\mathbb Z$ obtained by composing
$i_*$ with `quadraticCoordinate`. The latter takes the coordinate at
$\tau$ in the sum-zero lattice on the two embeddings of $E$.
`quadraticMatchedTorus_sT_apply` gives
$$s_T(y)=(-1)^{c_\tau(y)}$$
by pulling the character `quadraticKappa` back along $i$. For a generator
$y$, its multiples include $c_\tau^{-1}(1)$. Thus $c_\tau(y)$ is a unit
in $\mathbb Z$, hence $1$ or $-1$, and the sign is $-1$ in either case.

## Every coroot

`coroot_generates_of_rankOne` applies to any finite reduced root datum
with cocharacter lattice isomorphic to $\mathbb Z$ and full integral
coroot span. Two coroots are linearly dependent, since the lattice has
rank one. Reducedness of the dual datum then identifies each coroot
with a fixed coroot or its negative. The span of that single coroot
contains the full coroot span and hence every cocharacter.

For a datum $P$ satisfying these hypotheses on $X_*(T_K)$,
`quadratic_dualRootValue` evaluates the dual norm at every root of $P$.
The defining formula reduces it to $s_T(\alpha^\vee)=-1$. The integral
span condition matters because an even multiple of a generator would
give $+1$. This calculation takes the datum and the torus isomorphism
as inputs and makes no assertion about matching elements.
