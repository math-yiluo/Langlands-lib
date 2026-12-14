# Local flag coordinates at conjugates of regular elements

`RegularFlagLiftStatement` combines the geometry of the exponential conjugation slice with the finite flag representatives of `AdjointFlagSectionsStatement`. It is an internal step for estimating the reciprocal Weyl denominator.

Suppose the real reductive group has inner type and equals its norm-one subgroup. Fix a graded basis of its complex Lie algebra such that dagger sends negative vectors into the nonnegative filtration. There are finitely many frames $k$ in the group of complex Lie automorphisms fixing the center pointwise, and a compact set of endomorphisms, with the following property.

Let $g$ be regular and fix a Cartan pointwise, and set $a=xgx^{-1}$. For one of these frames there is an endomorphism coordinate $U$ of class $C^1$ at $a$ whose value there lies in the compact set. There is also a Cartan subgroup coordinate $d$ with $d(a)=g$. Near $a$, the value $U(z)$ is the adjoint of a strictly negative vector. With $K=k\exp U(z)$ one has
$$
K^{-1}\operatorname{Ad}(z)K=p\operatorname{Ad}(d(z))p^{-1}
$$
for some filtration-preserving $p$ in the same automorphism group, depending on $z$. No smoothness of $p$ or $d$ is required. The statement only uses compatibility of the basis with the bracket and dagger. Choosing a root basis later will relate the right side to triangular matrices.
