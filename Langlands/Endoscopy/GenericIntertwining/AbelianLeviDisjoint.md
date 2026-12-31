# Comparison of inducing characters for an abelian Levi

Let $G$ be a real reductive group with connected real points and let $P$ have abelian Levi subgroup $L$. Write $l=m(l)\exp H(l)$ for its zero Levi and split factors. Suppose finite-dimensional unitary data $\delta,\delta'$ on the zero Levi and exponents $\nu,\nu'$ give continuous multiplicative characters

$$\chi(l)=e^{\nu(H(l))}\operatorname{tr}\delta(m(l)),\qquad
\chi'(l)=e^{\nu'(H(l))}\operatorname{tr}\delta'(m(l)).$$

Assume the space of $\delta$ is nontrivial. If the normalized inductions are equivalent by a continuous linear isomorphism, `conjugate_inducing_characters` gives $g\in G$ such that for every $x\in L$ there is $y\in L$ with $y=gxg^{-1}$ and $\chi(y)=\chi'(x)$.

## Traces on the zero group

Use the operator trace of the finite-dimensional action as the function `inducingTrace` on the zero group's Levi data. The zero group of the zero Levi is the whole zero Levi. Thus the inducing term on $l$ equals $|D_L(l)|^{1/2}\chi(l)$. Conjugation invariance on $L$ follows from commutativity. The proof combines `hasTraceOn_leviConjugationFiberSum` with `leviConjugationFiberSum_eq_inducedCharacter` on the conull strongly regular set, as in `InducedCharacterFiniteDimensionalDistribution`. This supplies the integrated trace formula for test functions with trivial split character.

Transport these traces along the intertwining isomorphism using `hasTraceOn_of_continuousLinearEquiv`. Uniqueness in `ae_eq_of_hasTraceOn` makes the two induced character functions equal almost everywhere on the ambient zero group. Their difference is conjugation invariant. Comparing that difference to the continuous zero function in `ae_cartanSubgroup_of_ae_eq` gives equality at almost every regular point of the Cartan subgroup from `AbelianLeviCartan`.

## Matching on the Cartan subgroup

By `exists_ae_isLeviClassRepresentatives_cartanLeviConjugate` there is a fixed nonempty finite set $S$ of normalizer elements giving representatives $nhn^{-1}$ without repetitions for almost every regular Cartan element $h$. Regular elements are conull. Expand both induced characters using `inducedCharacter_eq`. The common ambient discriminant is nonzero by regularity, and the Levi discriminant is constant and nonzero there by `abs_weylDiscriminant_levi`. After cancellation one gets

$$\sum_{n\in S}\chi(nhn^{-1})=\sum_{n\in S}\chi'(nhn^{-1}).$$

Conjugation into $L$ is a continuous homomorphism. The sums are continuous, so equality for Haar almost every $h$ gives equality everywhere. `exists_matching_character` now identifies two summands as functions. Substituting $j^{-1}hj$ for $h$, where $j$ indexes the second summand, gives a single conjugator $ij^{-1}$ for all elements of $L$ in the ambient zero group.

## The split centre

For $X$ in the ambient split centre's Lie algebra, `normalizedInductionRep_exp_lieSplitComponent` gives the two scalar actions of $\exp X$. Apply the equivalence to a nonzero vector, available by `normalizedInductionNontrivial`. The scalars agree. The trace identities at $1$ and on split exponentials identify these scalars with the two characters on that central factor. Every Levi element factors via `zeroProjection_mul_splitProjection` into an element of the zero group and a central split exponential. The latter lies in $L$, so the first factor also lies in $L$. Multiplying the two character identities proves the result with the same conjugator.
