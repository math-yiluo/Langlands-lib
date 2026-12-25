# A common denominator in the power series ring

`Langlands.GroupScheme.CharacterAction.boundedExtension` proves
`BoundedExtensionStatement`. Write $F=K((t))$ for the Laurent field,
$R=K[[t]]$ for the power series ring and $L/F$ for the finite extension.

## The valuation subring

The ring $R$ is a discrete valuation ring with fraction field $F$, and it
is henselian by the instance
`Langlands.CommutativeAlgebra.powerSeries_henselianLocalRing`. The
integral closure theorems for a henselian discrete valuation ring,
`Stacks.DiscreteValuationRing.Ramification.isDiscreteValuationRing_integralClosure`
and `isFractionRing_integralClosure`, show that the integral closure $C$ of
$R$ in $L$ is a discrete valuation ring with fraction field $L$. Since $C$
is a valuation ring with fraction field $L$, every $x\in L$ satisfies
$x\in C$ or $x^{-1}\in C$, so $C$ is the underlying subring of a valuation
subring $O$ of $L$. By construction $z\in O$ holds exactly when $z$ is
integral over $R$, and $O$ is a discrete valuation ring because $C$ is.

## The denominator criterion

The private lemma `bounded_iff_denominator` proves, for any valuation
subring $O$ of $L$ whose elements are exactly the elements integral over
$R$, that a sequence $x$ lies in `boundedSequences O` if and only if some
nonzero $r\in R$ makes every $r x_i$ integral over $R$.

If the sequence is bounded by a value $b$, lift $b$ to an element $y$ of
$L$ with valuation $b$. Every term has the form $a_i y$ with $a_i\in O$,
also when $b$ is zero. Since $y$ is integral over the fraction field $F$
of $R$, clearing denominators gives $0\ne r\in R$ with $ry$ integral over
$R$. Each $r x_i = a_i(ry)$ is then a product of integral elements, hence
integral. Conversely, if $r\neq 0$ is a common denominator, the image of
$r$ in $L$ is nonzero because $R\to F$ is injective, and every $x_i$ has
valuation at most that of $1/r$, since $x_i=(r x_i)\cdot r^{-1}$ with
$r x_i\in O$.

## Automorphisms

An $F$-algebra automorphism $\sigma$ of $L$ fixes the image of every
$r\in R$, because $R\to L$ factors through $F$. It carries integral
elements to integral elements, so a common denominator of the sequence
$(x_i)$ is one of $(\sigma(x_i))$; applying the same argument to
$\sigma^{-1}$ gives the converse.

## Comparison with the Laurent valuation

The private lemma `laurent_integral` shows that a Laurent series has
valuation at most one exactly when it is integral over $R$: such series are
the images of power series (`LaurentSeries.val_le_one_iff_eq_coe`), and
$R$ is integrally closed in $F$. The denominator criterion therefore also
describes `boundedSequences` for the Laurent valuation subring. Because
$R\to L$ factors through $F$, the element $r x_i$ for $x_i\in F$ is the
image of the Laurent series $r x_i$, and integrality over $R$ is preserved
and reflected by the injective map $F\to L$ (`isIntegral_algebraMap_iff`).
The two criteria thus hold with the same denominators, which gives the last
equivalence.
