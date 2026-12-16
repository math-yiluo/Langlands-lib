# Bounded extensions and ideals

In `Langlands.AlgebraicGeometry.NormalizationModuli`, `IsBounded f d I` describes
an injective map of commutative rings $f:B\to C$ for which $f(d)$ is regular,
$f(d)C\subseteq f(B)$, and $I=f^{-1}(f(d)C)$. This is the algebraic condition
suggested by the discriminant bound of `NormalizationModuli.TraceBound`.
The identification of the extension with a blowup chart follows from the
single denominator and the definition of `GroupScheme.Dilatation.coordinateAlgebra`.

## Characterization

The ideal contains $d$ and satisfies $I^2=(d)I$ by `numeratorIdeal_sq`.
For any $g:B\to D$ with $g(d)$ regular, `IsBounded.existsUnique_lift` gives a
unique lift through $f$ exactly when $g(I)\subseteq g(d)D$.
Applying this criterion in both directions and to the composites gives the
unique isomorphism between two bounded extensions with the same ideal.
Multiplying by $f(d)$ and taking the unique preimage under $f$ gives a
$B$-linear equivalence $C\simeq I$. Thus $C$ is module-finite if $I$ is finitely
generated.

Conversely, suppose $d$ is regular in $B$, $d\in I$, and $I^2\subseteq(d)I$.
The algebra $B[I/d]\subseteq B[1/d]$ realizes `IsBounded`.
Induction on the generated algebra writes every element as $a/d$ with $a\in I$.
The only step that increases the power of the denominator is multiplication,
where $ab=dc$ with $c\in I$ reduces $(a/d)(b/d)$ to $c/d$.
Regularity gives the injectivity into the localization, so equality of
numerators there is equality in $B$. This recovers exactly $I$.

## Base change

Let $C'$ be the pushout of $B\to C$ along $B\to B'$, and write $d'$ for the
image of $d$ in $B'$. If $d'$ is regular in $B'$, then $B'\to C'$ is injective
and its numerator ideal is $IB'$. Indeed the linear numerator map $C\to B$
extends to $C'\to B'$ whose composite with $B'\to C'$ is multiplication
by $d'$. Every element of $C'$ has a numerator in $IB'$ by induction on
linear combinations of images of elements of $C$. Injectivity now gives the
ideal equality. If $d'$ also acts injectively on $C'$, the new extension is
bounded. `IsBounded.pushout` gives these conclusions for categorical pushouts
of commutative rings, using `CommRingCat.isPushout_iff_isPushout`.
