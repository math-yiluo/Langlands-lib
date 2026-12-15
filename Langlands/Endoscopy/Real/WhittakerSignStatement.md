# Permutation sign for Whittaker normalization

Kaletha–Mezo (arXiv:2605.06922v1), §4.6, pp. 27–28, define the correction
on the pinned adjoint side by $(-1)^{q(G)-q(G^a)}$. The argument for
Lemma 4.6.2 identifies $q(G)$ with the size of the set $X$ of positive
imaginary noncompact roots and $q(G^a)$ with the number of $a$-orbits on
$X$ for a suitable positive system. This sign enters the correspondence
after Lemma 5.2.5, p. 36, and thus the discrete comparison in AGIKMS
(arXiv:2410.13504v3), Appendix E.1.

`whittakerSign` is the sign of a given action $\sigma:A\to\mathrm{Perm}(X)$
on any finite set with decidable equality, embedded in the complex units.
`rootOrbitCount` counts classes for the same-cycle relation, including
singleton classes. The first part of `WhittakerSignStatement` asserts

$$
\mathrm{whittakerSign}(\sigma)(a)=(-1)^{|X|-|X/\langle\sigma(a)\rangle|}
$$

as complex numbers. A cycle of length $m$ contributes $m-1$ to the exponent.

The second part specializes to a coordinate model for the even orthogonal
outer involution. In the usual one-based indexing, the heights of the
positive roots $e_i-e_j$ and $e_i+e_j$ for $i<j$ in type $D_n$ are $j-i$
and $2n-i-j$. Both have parity $j-i$. When the simple roots are noncompact
as in the cited argument, odd height selects the noncompact roots.
`OddHeightD n` uses zero-based indices and a Boolean to distinguish the
two roots. `evenRootAction n` sends the generator of the order-two group
to `finalCoordinateFlip n`, which exchanges the signs exactly for pairs
ending at the final index. Each such pair contributes one fewer orbit than
roots. Their possible distances are $1,3,5,\ldots<n$. The statement gives
both the drop $\lfloor n/2\rfloor$ and the sign $(-1)^{\lfloor n/2\rfloor}$.
It includes the empty coordinate models in ranks zero and one.

This module defines the action and states the finite calculation. Applying
it to an actual real group requires the positive system, the identification
of the root action and the comparison of the two $q$ values. It does not
establish the comparison of Duflo and Whittaker extensions in Theorem 4.6.3.
