# Rational components and the Haar volume factor

`Langlands.Ngo.Counting.componentVolume` proves
[`ComponentVolumeStatement`](ComponentVolume.md). It gives the rational
quotient and volume calculation in Ngô, *Le lemme fondamental pour les
algèbres de Lie* (2010), Corollary 8.2.10, printed pp. 149–150.

## Lifting a fixed point

Write $H=(G^\sigma)_x$ and let $f$ be the restriction of $\varphi$ to $H$.
Equivariance gives $s(f(h))=f(h)$ for every $h\in H$. Conversely, if
$s(p)=p$, choose a lift $a\in G_x$ of $p$. Equivariance gives an element
of $G_x$ with underlying value $\sigma(a)$ and image $s(p)=p$. Thus
$a^{-1}\sigma(a)$ lies in $\ker\varphi$. By the Lang hypothesis there is
a $d\in\ker\varphi$ satisfying

$$a^{-1}\sigma(a)\sigma(d)=d.$$

Consequently $\sigma(ad)=ad$ and $\varphi(ad)=p$. This proves
`stabilizer_range_iff_fixed`.

## The quotient and its volume

`componentVolume_of_range` uses this description of the image of $f$.
Put $N=\ker f$ and $B=\ker(q\circ f)$, so $N\le B$. The restriction
$g=f|_B$ has kernel `N.subgroupOf B`. Its image is
$\{p\in P\mid q(p)=1,\ s(p)=p\}$ since any lift under $f$ of such a
$p$ already belongs to $B$. This description requires no action on the
codomain of $q$.

`QuotientGroup.quotientKerEquivRange` followed by the identification of
this image with `FixedKernel q s` gives the bijection $bN\mapsto f(b)$.
Taking `Nat.card` gives the relative index even before imposing any
topological assumptions.

Now suppose $H$ is a topological group with its Borel measurable space,
$N$ is open and $B$ is compact. `Haar.finiteIndex_subgroupOf_compact_open`
gives finiteness of $B/N$, which transfers across the bijection.
The subgroup $B$ is open because it contains $N$. For any Haar measure
$dt$, apply `ENNReal.toReal` to `Haar.relIndex_mul_measure` and substitute
the computed index to obtain

$$\bigl|\{p\in\ker q\mid s(p)=p\}\bigr|\,dt_{\mathbb R}(N)=dt_{\mathbb R}(B).$$

In the application on p. 150, $N$ and $B$ correspond to
$J_a^0(\mathcal O_v)$ and $J_a^{\flat,0}(\mathcal O_v)$, respectively.
The multiplier counts the $k$-points of $\mathcal P_v^0(J_a^0)$.
These geometric identifications and the Lang and topology hypotheses
are inputs to this calculation.
