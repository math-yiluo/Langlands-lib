# Generic members of a product of smooth packets

The connected endoscopic group in AGIKMS, *Local intertwining relations
and co-tempered A-packets*, arXiv:2410.13504v3, §1.6, p. 22, Remark
1.6.1(2), is a product. To apply the induction of Corollary D.1.3
(pp. 180–181) separately to its factors, one needs to pass from the
strong generic member property of each to that of the product. The
following algebraic statement isolates that step.

For subgroups $U\le G$, $N\le H$ and complex characters $\chi,\psi$
of the respective subgroups, `prodCharacter` is the character
$(u,n)\mapsto\chi(u)\psi(n)$ of $U\times N$. In the Whittaker
application the two pairs are representatives of Whittaker data.
The definitions make sense without imposing this restriction.

`ProductStrongStatement` asserts two facts.

1. For complex representations $\pi,\sigma$ of $G,H$, respectively,
   the space of $(\chi\boxtimes\psi)$-equivariant functionals on the
   external tensor product is nonzero if and only if the corresponding
   two spaces for the factors are both nonzero. Here the tensor product
   and the dual are algebraic.
2. For families indexed by $I,J$ with pairings $c:I\times S\to\mathbb C$
   and $d:J\times T\to\mathbb C$, assume `SmoothStrong` for each family
   with its own subgroup and character. Then `SmoothStrong` holds for
   the family $\pi_a\boxtimes\sigma_b$ indexed by $I\times J$ with pairing
   $((a,b),(s,t))\mapsto c(a,s)d(b,t)$ and product character.

The first assertion comes from evaluating on pure tensors and forming
products of linear forms. The second uses the first to identify the
generic pairs, then multiplies the two character values at the unique
generic pair. This applies to packets already expressed in product form.
The identification of a particular packet with such a family, including
the identification of its pairing, is a separate issue.
