# Estimating the normalized Bruhat sum

`bruhatFirstOrder` proves the [first-order formula](BruhatFirstOrderStatement.md).
By [normalization](BruhatOrderNormalization.md), the factor multiplying the
normalized torus order is
$$
\sum_{w\in W}q^{-L(w)},
$$
where $W$ is the relative Weyl group and $L(w)$ is the sum of the
multiplicities of the positive roots inverted by $w$.

## Constant and linear terms

Choose the [Coxeter system on the relative Weyl group](RelativeWeylCoxeterProof.md).
The ordinary length counts inverted reduced positive roots. Each such
root is among the inversions defining $L$ and has positive multiplicity,
so the length is at most $L$. In particular $L(w)=0$ forces $w=1$,
and the identity indeed has no inversions.

If $L(w)=1$, the Coxeter length is one, hence $w$ is a simple reflection
$s_a$. This reflection negates $a$, whose multiplicity must therefore be
one. Conversely, suppose the multiplicity of $a$ is one. Then $2a$ is
absent, because [the multiplicity of a multipliable root](MultipliableRelativeRootMultiplicityProof.md)
is twice that of its double when the centralizer is a maximal torus.
The Coxeter realization shows that $s_a$ preserves positivity away from
$a$ and $2a$. Its full inversion set is thus $\{a\}$, so $L(s_a)=1$.
These singleton sets distinguish the reflections, giving the bijection
used to compute the linear coefficient.

## Uniform remainder

The relative roots have nonzero, independent weight spaces in the Lie
module. Their number is at most $d=\dim G$. The
[faithful permutation action](ReductiveWeylFaithfulness.md) of $W$ on these
roots gives $\#W\le d!$. Each summand with $L(w)\ge 2$ lies between zero
and $1/q^2$. Adding these terms bounds their sum by $d!/q^2$, including
when the relative root set is empty.
