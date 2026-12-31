# From reciprocal descent to the average over normalized pairs

`descentReciprocal` proves `DescentReciprocalStatement`. The comparison keeps the representative, measures and descent map fixed. Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.3.2, p. 789 uses the fixed component order to the first power. The application to the auxiliary group in VII.5.8, p. 828 uses the inverse order, which appears as an inverse chamber stabilizer order on p. 830.

## At the chosen representative

Write $m=|\Xi_\epsilon^{\Gamma_F}|$ and $B$ for `P.descended R D i y`. Under ellipticity and `GoodLevel`, unfolding `auxiliary` and `evaluate` gives $B=m b$. Here $b$ is `DescentXi.base`, the stable unipotent evaluation after descent multiplied by the Tamagawa ratio. The scalar in `value` gives $(m^2)^{-1} B=m^{-1} b$. Lean treats the zero scalar separately before cancelling, so this step needs no finiteness premise.

For any $B$, the equality $(m^2)^{-1} B=B$ implies $B=0$ or $(m^2)^{-1}=1$ by subtracting and using the vector space structure. In the second case $m^2=1$ in the natural numbers, so $m$ divides one. Both $m=1$ and $B=0$ suffice for equality. This criterion holds even outside the elliptic good-level locus.

## At a normalized target pair

Assume the chamber, marking, refinement, triple and component statements of the target, continuity of the Weyl actions, finiteness of eligible classes and the local data at the zero test. For a triple $z$ above a pair $p$, take its image under the given projection to the descended data. The local covering at this index supplies the component diagram and projection for $z$. By `DescentXiStatement` the fixed components at its source representative are in bijection with the source chamber stabilizer, as in VII.5.8(4), pp. 829–830. Write $m_z$ for their common order.

`scaledSummand` uses the marked sum with `value` at the source. A nonzero scaled value must satisfy the two tests defining eligibility. Thus `split_summand` restricts the sum to the finite admissible pairs and moves the scalar through both the source weight and the weighted transfer. Each original contribution $T_z$ becomes $m_z^{-2}T_z$. The fibre partition from `DescentTriplesStatement` writes the original refined sum over the same triples. With $w(p)$ the target weight, `scaledRefined_eq_sub_excess` gives

$$
R^-(p)=w(p)^{-1}\sum_z m_z^{-2} T_z
      =\operatorname{refined}(p)-\operatorname{excess}(p),
$$

since the excess subtracts the fraction $1-m_z^{-2}$ of each contribution.

## Summing over the fibre

`expansion_eq_sum` treats the proper indices and the optional principal index separately. In the inner case the principal norm is the identity, so its fibre contributes exactly the principal value. Scaling can only shrink the support in a norm fibre. Consequently `total` applies the marking formula to the scaled family. For a torus representative over a datum $j$, summing over target pairs gives the weighted term for $j$ multiplied by the outer order and the source Weyl order. By the count in `DescentRefinementStatement`, grouping by $j$ in `forget_sum` replaces those multiplicities by the target Weyl order $|W|$.

Let $S$ be the normalized target fibre. It is finite and nonempty, and $|S| w(p)=|W|$ for each $p\in S$. Interchanging the two finite sums and cancelling $|W|$ gives the analogue of VII.5.1(4)–(6), pp. 812–814,

$$
\operatorname{expansion}^-(x)=|S|^{-1}\sum_{p\in S}R^-(p).
$$

If every original refined term is the invariant coefficient plus its excess, this is an average of that single coefficient. The proof uses no vanishing assumption on the excess.
