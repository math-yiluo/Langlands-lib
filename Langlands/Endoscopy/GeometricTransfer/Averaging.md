# Automorphisms and induction on the dual

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.7 (pp. 134–135), a choice identifying a relevant Levi with the space of
an endoscopic pair affects the restriction map. The automorphisms of the pair
act on the stable test space. This module proves the linear algebra governing
a change of identification by such an automorphism.

Let $V$ be a complex vector space and $G$ a finite subgroup of its linear
automorphisms. Let $W$ be a subspace of the algebraic dual. `DualStable G W`
means that precomposition with each $g\in G$ preserves $W$. For example,
`dualStable_annihilator` applies when the tests annihilated by $W$ are given
by a $G$-stable subspace $N$ and $W=N^\perp$. The arguments also apply to a
stable subspace of continuous forms carried into the algebraic dual.

`average` is $P=|G|^{-1}\sum_g g$ on tests, and `residual` is $1-P$.
Reindexing the finite sum on either side gives $gP=Pg=P$, and averaging a
fixed vector leaves it unchanged. `average_commute` allows an additional
operator, such as a cutoff, commuting with $G$ to pass through the average.

The images of $W$ under the two transpose projections are `invariant` and
`nonInvariant`. Under `DualStable G W`, their membership criteria say that a
form belongs to $W$ and respectively is fixed under precomposition or vanishes
on the image of $P$. In `dual_split` the two projections yield a direct sum
decomposition of $W$. Any stable complement to the fixed subspace contains
the average of each of its forms. Such an average is invariant, hence zero.
This proves containment in `nonInvariant`, and the two direct sums imply
equality in `unique_complement`.

For a restriction $R:Y\to V$, the transposes of $R$ and $gR$ agree on
invariant forms by `invariant_induction`. On a stable subspace their images
coincide, since both $g$ and $g^{-1}$ act on the subspace. In particular,
`nonInvariant_induction_image` gives independence of the induced noninvariant
subspace under this change. The geometric identification of two choices by
an element of the given group is a separate hypothesis.
