# Dilation in chamber coordinates

For a compactly supported smooth function $\psi:E\to\mathbb C$ on a real
normed space, suppose $\psi=1$ near zero and $\psi(x)=0$ for
$\lVert x\rVert\ge 1$. Then `RayJet.shrinking_dilate` shows that
$$
   \chi_t(x)=\psi(t^{-1}x),\qquad t>0,
$$
satisfies `Shrinking` with loss $i$ at order $i$. In particular, the
vanishing required for `Shrinking.small` at order $n$ is through $n$.

Compact support gives a uniform bound $B_i$ on the norm of $D^i\psi$.
Precomposing with the dilation applies the same linear map to each of
the $i$ arguments of this derivative, giving the bound $B_i t^{-i}$.
In finite dimension, `unitBump` uses a real smooth bump of inner radius
$1/2$ and outer radius $1$, followed by the inclusion into $\mathbb C$.
`shrinking_unitBump` applies the estimate to this function.

`dilate_comp` preserves agreement of base functions along any real linear
map, since linear maps commute with scalar multiplication. Independent
choices of base bumps in different spaces need not have this agreement.

This construction supplies multipliers for the derivative estimates
motivated by Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.5.2, pp. 121–124. It does not assert that a given
family of chamber multipliers acts on the space of orbital integrals.
