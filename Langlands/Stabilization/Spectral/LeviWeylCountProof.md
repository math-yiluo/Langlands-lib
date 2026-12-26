# Counting semistandard conjugates of an inducing Levi

`leviWeylCount` proves `LeviWeylCountStatement`. Arthur §3.1, (3.1.1), p. 124,
sums over the Levi subgroups containing the fixed minimal Levi, with the factor
$|W_0^M|/|W_0^G|$. Mœglin–Waldspurger X.5.1, p. 1205, take the Levi subgroups
up to rational conjugacy. The count gives the number of semistandard Levi
subgroups in the rational conjugacy class of the inducing Levi and relates it
to the Weyl orders. The Lean conclusion contains no equality of spectral sums.

Write $T$ for the chosen maximal split torus, $C$ and $N$ for the rational
points of its centralizer and normalizer, $L$ for the rational points of the
standard Levi, and $Q$ for the normalizer of $L$ in $G(F)$.

## Coverage of the conjugates

Suppose $C \subseteq g L g^{-1}$ (the private lemma `adjust`). The rational
points of $g^{-1} T g$ then lie in $L$. Rational point density for the split
torus (`reductiveRationalPointDensity`) and closedness of the Levi give the
inclusion of subgroup functors
(`SubgroupFunctor.range_le_of_dense_rationalPoints`). Lift both $T$ and
$g^{-1} T g$ into the Levi. Applied to $g^{-1}$,
`exists_mul_mem_normalizerPoints_of_closedSubgroup` uses conjugacy of maximal
split tori inside the Levi to give $m \in L$ with $m g^{-1} \in N$. Inverting,
$g m^{-1} \in N$ with $m^{-1} \in L$. Right multiplication by an element of $L$
preserves the conjugate $g L g^{-1}$, which proves `CoversConjugates`.

## The order identity

By definition `ambientOrder` is the cardinality of the quotient of $N$ by $C$,
that is, the relative index $[N:C]$. Since $C \subseteq L$, every $g \in Q$
satisfies $C \subseteq g L g^{-1} = L$, so it admits the same adjustment. Hence
$Q = (N \cap Q)L$. Inside $Q$, the relative index of $L$ in $N \cap Q$ thus
equals $[Q:L]$. Two applications of `Subgroup.relIndex_inf_mul_relIndex` to the
chain $C \subseteq N \cap L \subseteq N \cap Q \subseteq N$ give
$$
[N:C] = [N:N \cap Q]\,[N \cap L:C]\,[Q:L].
$$
The first factor is `orbitSize`, which counts conjugates, and the second is
`internalOrder`, the internal Weyl order.
For the last factor, naturality of the diagonal embedding and the identification
of the standard Levi with the specified Levi image show that $L$ maps onto
`parabolicLeviRationalImage`. Pulling the normalizer back along this injective
embedding with `Subgroup.comap_normalizer_eq_of_le_range` recovers $Q$.
Invariance of relative index under injective maps identifies $[Q:L]$ with
`normalizerOrder` in the adelic formulation.
