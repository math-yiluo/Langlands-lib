# Transport of the Weil weight inequalities to arithmetic complexes

The theorem `arithmeticDirectBounds` proves
[ArithmeticDirectBoundsStatement](ArithmeticDirectBounds.md). Let $f:X\to Y$
be a separated morphism of finite type between separated schemes of finite
type over a finite field $k$. Write $W_X$ and $W_Y$ for the canonical Weil
realizations with $\overline{\mathbf Q}_\ell$ coefficients, where $\ell$ is
invertible in $k$. Fix a complex embedding of the coefficient field and a
real threshold $w$. The following are the pullback and direct image clauses
of Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100
(1982), 5.1.13 and 5.1.14 (i) and (i*), p. 128, expressed using the
[arithmetic weight predicates](ArithmeticVanishing.md).

## The upper bound

For $L$ on $Y$, pull back the bound $\le w$ on $W_Y L$ by the first
clause of [finiteWeightDetection](FiniteWeightDetectionProof.md). This
clause holds for arbitrary $f$. Transport the result from $f^* W_Y L$
to $W_X(f^*L)$ by the inverse of `weilRealizationUpperStarIso`.

For $K$ on $X$, `WeilComplex.IsMixedOfWeightsAtMost.derivedLowerShriek`
preserves the bound $\le w$ on $W_X K$. The inverse of
`weilRealizationLowerShriekIso` identifies $Rf_!W_X K$ with $W_Y(Rf_!K)$.
Here `compactificationOverField f` is the compactification used to define
`boundedConstructibleLowerShriek`.

## The lower bound

A lower bound $\ge w$ on $K$ means that the Weil Verdier dual $D_X W_X K$
has upper bound $-w$. Apply the same Weil estimate for $Rf_!$ to this dual.
The resulting bound transports along
$$
 Rf_! D_X W_X K \simeq D_Y Rf_* W_X K \simeq D_Y W_Y(Rf_* K).
$$
The first isomorphism reverses the comparison in
`WeilComplex.nonempty_verdierDual_derivedLowerStar_iso`. The second is
the contravariant dual of [realizationPushIso](ArithmeticMixedProof.md)
for the given `PushStable` witness. The bound $\le -w$ on the final object
is exactly the required lower bound on $Rf_*K$.
