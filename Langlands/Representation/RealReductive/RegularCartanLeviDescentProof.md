# Descent of a regular element in a θ-stable Cartan subgroup

`regularCartanLeviDescent` proves `RegularCartanLeviDescentStatement`. The proof
implements the structural step of Wallach, *Real Reductive Groups I* (1988),
§7.4.1, printed pp. 243–244, in the full Levi group.

## Compact centralizer

For a regular element of an elliptic Cartan subgroup $H$, its fixed algebra equals
the given Cartan algebra. By `centralizer_le_normalizer_fixed_of_innerType` the
centralizer in the zero group therefore lies in the normalizer of $H$. This
normalizer is covered by finitely many translates of $H$ because the Cartan Weyl
group is finite. Each translate has compact image in the ambient group by
`isCompact_cartanSubgroup_of_isEllipticCartan`. The intersection of the ambient
centralizer with the zero group is closed, hence compact in this finite union.

## Regularity in the Levi group

A regular direction in the split part of the Cartan gives a cuspidal parabolic
by `exists_cuspidalParabolic_of_cartan_splitRegular`. The attaching Cartan algebra
in the full Levi $L$ is elliptic and maps isomorphically to the original Cartan
algebra by inclusion. This gives equality of the two Lie algebra ranks.

For $z\in L$ regular in $G$, the multiplicity of zero for $\operatorname{Ad}(z)-1$
on the ambient Lie algebra is at most that rank. The characteristic polynomial
factorization in `ParabolicDiscriminant` bounds the corresponding multiplicity
on the Levi algebra by the ambient one. Since $L$ is of inner type,
`rank_le_natTrailingDegree_of_innerType` gives the reverse bound by the common
rank. The coefficient at that rank is therefore nonzero, giving Levi regularity.

Finally `cartanLeviSplitEquiv` writes $\gamma=t\exp Y$. The Levi discriminant
depends only on the zero Levi component, which agrees for $\gamma$ and $t$.
Thus $t$ is regular in $L$, and the compact centralizer argument applies to its
elliptic Cartan subgroup there.

The module also records the consequences of regularity for the nilradical
change of variables. For a regular Levi element $z$ in the ambient group,
the kernel of $\operatorname{Ad}(z)-1$ on the nilradical vanishes. Indeed a
kernel vector lies with the defining split direction in the fixed Cartan
algebra, hence commutes with that direction. Its sequence under contraction
is therefore constant, and has limit zero. This proves injectivity for the
Lang differential at parameter $z^{-1}$. The nilradical Jacobian is invariant
under Levi conjugation since the corresponding linear maps are conjugate.
