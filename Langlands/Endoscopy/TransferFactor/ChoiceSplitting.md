# Constructing the splitting invariant

`Splitting.splittingInvariant` constructs the cocycle of Langlands and Shelstad,
*On the definition of transfer factors*, §2, in the conventions of
[SplittingInvariant](SplittingInvariant.md). The inputs include a rational splitting,
a conjugating isomorphism $e$ from the pinned torus to $T_K$ induced by $h$, and
$a$-data on a set containing all the roots transported by $e$.
`Splitting.conjugator` supplies such an isomorphism for a maximal torus by
conjugacy over the algebraically closed field $K$.

For the canonical Tits section $n$, `titsSimple` and `titsSection` identify its
simple factors and their reduced products with the representatives allowed by the
definition. Both $h$ and $\sigma h$ conjugate the pinned torus onto $T_K$. For the
second assertion, apply $\sigma$ to the pointwise conjugacy for $h$ at
$\sigma^{-1}z$ and recover a conjugating isomorphism. Comparing the two gives
$$
  h^{-1}\sigma(h)=n(w_\sigma)t_\sigma
$$
with $t_\sigma$ in the pinned torus. On characters transported by $e$ the action
of $\sigma$ is the pinned action followed by $w_\sigma$. Composing these actions
and cancelling the pinned action proves the twisted product law for $w_\sigma$.

Write $A$ for the pullback of the $a$-data. The corrected representative
$F(w)=\mathrm{factor}(n,A,w)$ of [SplittingFactors](SplittingFactors.md) satisfies
$F(w_{\sigma\tau})=F(w_\sigma)\,\sigma(F(w_\tau))$. Indeed `smul_factor` uses
Galois equivariance of the transported $a$-data, and `factor_mul` uses their sign
under negation. The point `comparisonPoint` of
[SplittingComparison](SplittingComparison.md) then has image
$h F(w_\sigma)\sigma(h)^{-1}$ under the inclusion of $T$. Injectivity proves the
cocycle law. Locally $\sigma(h)$ is constant, hence so is $w_\sigma$ by uniqueness
of the normalizer coset. This proves local constancy of the point and allows us
to take its class with `lcClass`. The identity `cocycle_eq` puts the image formula
in the form required by `IsSplittingInvariant`.
