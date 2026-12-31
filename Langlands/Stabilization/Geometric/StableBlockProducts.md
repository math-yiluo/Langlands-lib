# Prescribed stable distributions from local products

In the setting of [StableBlockGerm](StableBlockGerm.md), fix a stable basis element $b$ over a semisimple part $p$, the regular normalization, compatible measures and the centre and projected support data for restricting Levi functions. The aim is to evaluate $b$ on the Levi classes occurring in Arthur, *A stable trace formula III*, §3, pp. 39–41. This module derives a product description using the duals of the local germ spaces.

At each place $i$, `BlockDist` consists of the linear forms on the measured stable test quotient that annihilate classes with regular values zero along `nearBlock` at $p$. The filter uses stable clopen neighbourhoods at finite places and the whole fibre space at infinity. For a full Levi class $x$, `blockValues` gives the function $T(x)$ on tuples of these forms, evaluated by `leviDistribution`.

By `leviRead_mem`, the regular values of $x$ lie in the product span. Thus [GermTensor.detect](LeviGermDetection.md) identifies $T(x)=0$ with vanishing of the product germ. By `leviForm_factor` this implies that $b$ vanishes after restriction to central height. Applying the dual map of $T$ gives `block_factor`. There is a linear functional $a$ on tuple functions satisfying
$$
a(T(x))=b(\operatorname{restrictLevi}(x))
$$
for every $x$, where $b$ acts on the stable quotient. Its values outside the range of $T$ may depend on the choice of extension.

`block_interpolate` gives a finite formula on any finite-dimensional subspace $U$ of Levi classes. The kernels of all tuple evaluations on $U$ intersect in a subspace of the kernel of $b$ after restriction. Finite-dimensional duality now writes this last form on $U$ as a finite linear combination of tuple evaluations. The coefficients can depend on $U$. The result does not assert a global finite expansion of $b$ or identify these local forms with a particular Arthur basis.
