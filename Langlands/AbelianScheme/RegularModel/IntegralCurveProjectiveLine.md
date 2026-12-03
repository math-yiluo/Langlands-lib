# Degree-one line bundles on proper integral curves of genus zero

Let \(E\) be a proper integral curve over a field \(k\) with
\(\Gamma(E,\mathcal O_E)=k\) and \(H^1(E,\mathcal O_E)=0\). An invertible
module \(L\) of degree one determines an isomorphism
\(\phi\colon E\to\mathbf P^1_k\) with \(\phi^*\mathcal O(1)\cong L\).
This is the degree-one case of the characterization of the projective
line in the Stacks Project, version ed88ff78, *Algebraic Curves*,
Proposition 10.4 (tag 0C6U, pp. 20–21).
[Proposition 10.4](https://stacks.math.columbia.edu/tag/0C6U)

The proof uses dimension-one vanishing to write \(\chi(L)=h^0(L)-h^1(L)\).
Since \(\chi(\mathcal O_E)=1\), this gives \(h^0(L)\ge 2\). The zero
scheme of a nonzero section is effective Cartier. Its finite algebra
of global functions has dimension one by the degree formula for an
effective Cartier divisor. The algebra is \(k\) itself, so the divisor
is a rational point. The kernel of restriction to this point has
space of sections of dimension one, since the divisor's ideal
tensored with \(L\) is trivial. The restriction sequence therefore
gives another section generating \(L\) at the point. The two sections
together generate \(L\) everywhere and define a nonconstant morphism
to the projective line.

The morphism is proper with finite fibres by the dimension bound.
Over the projective line its stalk maps are injective, and the source
stalks are torsion-free over the target valuation rings, so it is flat.
The infinity divisor on the line has bundle \(\mathcal O(1)\). Its
pullback is finite over \(k\) and has degree \(\deg L=1\). Constancy of
the rank of the finite flat morphism shows that it has rank one, hence
is an isomorphism. The twist isomorphism from the two sections gives
the asserted identification of \(L\). `projectiveLineIsoOfDegreeOne`
chooses such an isomorphism and records both its compatibility with the
base and its identification of the twist.

The same Euler characteristic argument gives a nonzero section of an
invertible module of degree zero on \(E\). In that case the zero scheme
has degree zero, so it is empty and the section trivializes the module.
