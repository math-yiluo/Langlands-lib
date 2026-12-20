# Fixed points after quotienting by translations

Take two translation lattices parametrized by the same group $\Lambda$,
with coset spaces $X=G/K$ and $X'=G'/K'$. Write $Y$ and $Y'$ for their
translation quotients. A `TranslationLattice.FrobeniusLift` consists of
an endomorphism $\sigma$ of $X'$ satisfying $\sigma^n=1$ together with
an injection $X\to X'$ with image exactly the fixed points. Both maps
commute with translations. This is the input before taking the quotient.

The induced maps `act` on $Y'$ and `extend` from $Y$ to $Y'$ are defined
using representatives. Their formulas on projections follow from
translation equivariance. Thus `act` has $n$-th power equal to the
identity, while `extend` is injective with image contained in the fixed
points.

Assume $n>0$, that the compact factor $T'$ contains every compact subgroup
of $H'$, and that the stabilizers in $H'$ of individual cosets lie in
$T'$. Then the induced map $Y\to (Y')^\sigma$ is a bijection (`fixedEquiv`).
Indeed, for a fixed translation class represented by $x'$, there is some
$l\in\Lambda$ with $\sigma x'=l\cdot x'$. Commutation gives
$\sigma^k x'=l^k\cdot x'$ for all $k$. At $k=n$, freeness gives $l^n=1$.
Its image in $H'$ therefore generates a finite subgroup. This subgroup
is compact, hence lies in $T'$, so the complement condition forces $l=1$
(`no_torsion`). Thus $x'$ itself is fixed (`fixed_project`) and comes from
$X$.

For $n=\ell^r$ with $\ell$ prime, suppose that real weights $v$ on $Y$
and $w$ on $Y'$ have finite support, that $w$ is invariant, and that it
restricts to $v$. Suppose also that its complex values lie in an additive
subgroup $B$ of $\mathbb C$. The theorem `FrobeniusLift.error` gives

$$
 \sum_{y'\in\operatorname{supp}(w)}w(y')-
 \sum_{y\in\operatorname{supp}(v)}v(y)=\ell b,\qquad b\in B.
$$

The weight conditions are checked on projections of cosets. The proof
restricts the endomorphism to the support and identifies its fixed points
there with the support of $v$ via the bijection above. Now
`PrimeDescent.weighted_fixed` applies. This derives the congruence needed
for the sums of `LieSumData.weightedCount_eq_sum` from descent of cosets
and compatibility of weights.
