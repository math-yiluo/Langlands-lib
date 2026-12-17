# Patching flat modules across a principal divisor

`Residue t R` says that the structural map from $A$ to $R$ is surjective
with kernel $(t)$. This internal presentation allows two rings $A\to B$
to use the very same quotient $R$ with compatible structural maps, as in
the affine diagram of [Cartier patching](../../GroupScheme/TorsorCartierPatch.md).
It follows from right exactness of tensor product that every element of
$R\otimes_A M$ is $1\otimes m$, vanishing exactly for $m\in tM$.

`flatPatching` assumes that $t$ is regular in both rings, with
$R=A/tA=B/tB$ as above. Let $X$ be flat over $A$ with $t$ invertible on
$X$, and $Y$ flat over $B$. Suppose that $Z$ is simultaneously the base
change of $X$ to $B$ and the localization of $Y$ at $t$. Given a module
$P$ of matching pairs, expressed by commutativity, joint injectivity and
the existence of lifts, the theorem proves

$$ P[1/t] \simeq X, \qquad B\otimes_A P\simeq Y, \qquad P\text{ flat over } A. $$

The identifications are induced by the given projections. The proof uses
no finiteness of the modules or flatness of $B$ over $A$.

## Regularity and flatness

`Residue.regular_tensor` treats two modules $M,N$ on which $t$ acts
injectively, assuming $R\otimes_A M$ flat over $R$. Take a free
presentation $K\hookrightarrow F\twoheadrightarrow N$. Regularity on $N$
makes $K/tK\to F/tF$ injective. By the flatness hypothesis it is still
injective after tensoring over $R$ with $M/tM$. Thus any element of
$M\otimes K$ mapping to a multiple of $t$ in $M\otimes F$ is itself a
multiple of $t$. To cancel $t$ on $M\otimes N$, lift an element killed by
$t$ to $x$ in $M\otimes F$. Lift $tx$ in turn to $M\otimes K$, divide the
lift by $t$ as above and cancel $t$ in $M\otimes F$ using freeness. This
shows $x$ comes from $M\otimes K$.

For `Residue.flat`, take $N$ to be any ideal of $A$. Its tensor product
with $M$ therefore injects into its localization. Flatness of the localized
module over $A$ implies injectivity of the ideal test for $M$ by this
inclusion. This uses `Module.Flat.iff_lTensor_injective'`.

## Effectivity of matching pairs

Since $Y$ is flat, it embeds into $Z$. Hence $P$ embeds into $X$, and
clearing denominators in $Z$ proves $X=P[1/t]$. Moreover, if $p\in P$
projects to $ty$, divide its $X$ coordinate by $t$ and cancel in $Z$ to
get a matching pair projecting to $y$.

The base change map $B\otimes_A P\to Y$ becomes an isomorphism after
inverting $t$, by the two descriptions of $Z$. The source is $t$-regular
by `Residue.regular_tensor` applied to $B,P$ since $R\otimes_A B\simeq R$.
This proves injectivity. For surjectivity, if $ty$ is in the image, write
a preimage as $1\otimes p+tw$ by lifting coefficients modulo $t$ from $B$
to $A$. The projection of $p$ is $t$ times $y$ minus $t$ times the image
of $w$. The division property of matching pairs now puts $y$ in the image.
Induction removes any power of $t$ obtained by clearing denominators.
Finally, transitivity of base change gives
$R\otimes_A P\simeq R\otimes_B Y$, flat over $R$. Applying `Residue.flat`
finishes the proof.
