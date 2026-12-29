# Comparing the labels of all adapted pinnings

`Langlands.Endoscopy.Cover.pinnedLabel` proves `PinnedLabelStatement`.
For each adapted family $U$ there is a unique pair $p=(z,c)$ satisfying
`IsEndoscopicLabel`, and $p^2=1$. The defect $z$ is independent of $U$.
The ambiguity in $c$ is a coboundary of an adjoint torus point of order
dividing two. This is the matrix calculation of Kaletha, *Covers of
reductive groups and functoriality*, §3.1, Lemma 3.1.2 and (3.1.3).

## The section and its label

`pinnedLattice` gives a basis $e_i$ lifting the simple coroots, its
locally constant Galois permutation action $\pi$, and local constancy
of the action $\rho$ on the cocharacter lattice of the common torus.
Equivariance of the lattice map $f$ takes $\sigma e_i=e_{\pi(\sigma)i}$
to the corresponding action on the simple coroots.

In `section_locally_constant`, fix $\sigma$ and take a neighborhood on
which both $s(w)$ and $\rho(w^{-1})$ are constant. The equation on the
dual torus defining the relative Weyl element is then the same at $w$
and $\sigma$. By `TwistData.eq_omega` the relative Weyl element is
constant there. So is the product $m$ of its Tits lift and $s$.
`isGaloisWeylTwist` gives the required conjugation action of $m$ on the
dual torus.

`weakChevalley` and `adaptedPinning` supply an adapted family. For every
such family, `adaptedSigns` gives the sign of transport at parameter one.
Applying `endoscopicLabel` gives $(m_\sigma,\sigma)\in B$ and the unique
pair of square one. Its first coordinate satisfies
$$
m_\sigma m_\delta=j(z(\sigma,\delta))\,m_{\sigma\delta}.
$$
The values $c_\sigma(e_i)$ of the second coordinate are the multipliers
on the simple root maps, indexed by the target root.

## Changing the adapted family

Allow $U'$ to use a different weak Chevalley system for the same simple
lifts. The comparison in `adaptedSigns` gives signs $d_i$ such that
$U'_i(r)=U_i(d_i r)$ for every parameter. Take any pair $p'=(z',c')$
satisfying `IsEndoscopicLabel` for $U'$. In `common_label`, uniqueness
for $U'$ gives $(p')^2=1$. Right cancellation of $m_{\sigma\delta}$
in the two defect equations and injectivity of $j$ give $z=z'$.

To compare the multipliers, `change_signs` puts $k=\pi(\sigma)^{-1}i$,
$a=c_\sigma(e_i)$ and $a'=c'_\sigma(e_i)$. The two conjugation equations
give
$$
U_i(a d_k)=m_\sigma U_k(d_k)m_\sigma^{-1}
=m_\sigma U'_k(1)m_\sigma^{-1}=U_i(d_i a').
$$
Injectivity of $U_i$ gives $a d_k=d_i a'$. Since each sign is its own
inverse, $a^{-1}a'=d_i d_k^{-1}$. Let $t$ be `adjointPoint e d`, so
$t(e_i)=d_i$. The dual action evaluates $\sigma(t^{-1})$ at $e_i$ as
$t(e_k)^{-1}$. Checking on the basis therefore gives
$$
t^2=1,\qquad c_\sigma^{-1}c'_\sigma=t\,\sigma(t^{-1})
\quad\text{for all }\sigma.
$$

These two coordinate comparisons give `SameHyperClass`. By
`hyperClass_eq` the two pairs have the same class in `HyperClass f`.
Finally `hyperCocycle` gives equality of the evaluation characters
after precomposition with the Pontryagin dual of the quotient map.
