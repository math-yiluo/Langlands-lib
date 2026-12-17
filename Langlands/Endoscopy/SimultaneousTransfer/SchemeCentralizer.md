# Rational points of a twisted centralizer

`schemeCentralizer` proves [SchemeCentralizerStatement](AlgebraicOrbit.md).
Let $G$ be a group scheme over a field $F$, let $\theta$ be an automorphism
of $G$ over $F$, and fix $p\in G(F)$. Suppose $i:Z\to G$ represents the
fixed subgroup functor of $\operatorname{Int}(p)\circ\theta$, with $Z$
smooth and affine over $F$. Write $f=i_F$ for the map on rational points.

## The stabilizer

Representability gives an equality of subgroup functors. Evaluating it at
$\operatorname{Spec}F$ identifies the range of $f$ with the fixed points
of `adjointAt θ p`. By `comp_innerIso_hom` and `constantPoint_self`, the
condition on $x\in G(F)$ becomes

$$
p\theta(x)p^{-1}=x
\quad\Longleftrightarrow\quad p\theta(x)=xp
\quad\Longleftrightarrow\quad x^{-1}p\theta(x)=p.
$$

The last equation says that $x$ stabilizes $p$ in the
[twisted chart](../TwistedSpace.md). Hence the full stabilizer $C$ is
$f(Z(F))$. Representability also says that $i$ is a monomorphism over the
base, so cancellation after composing two sections with $i$ gives
injectivity of $f$.

## The coset set

Let $N$ be the image of $Z^\circ(F)$ in $Z(F)$. This is the normal subgroup
`IdentityComponent.rationalIdentitySubgroup Z`. Associativity of composition
identifies the map defining `neutralPoints i` with the composite of the
identity-component inclusion on sections and $f$. By `MonoidHom.range_comp`
its image is $H=f(N)$, in particular $H\le C$.

The lemma `quotientOfRange` applies to any injective group homomorphism $f$
and normal subgroup $N$ of its domain. Use `MonoidHom.ofInjective` to
identify the domain with the range. For $x,y\in Z(F)$ the two coset
relations then agree, since

$$
x^{-1}y\in N
\quad\Longleftrightarrow\quad yx^{-1}\in N
\quad\Longleftrightarrow\quad f(y)f(x)^{-1}\in H.
$$

The first equivalence uses normality and the second uses injectivity.
Thus `Quotient.congr` sends $xN$ to $Hf(x)$. Its inverse supplies the
required equivalence of sets
$H\backslash C\simeq Z(F)/N$. The [rational component quotient](../../GroupScheme/IdentityComponentRationalQuotient.md)
on the right counts exactly the components met by rational sections.

## Relation to transfer

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), I.1.1, pp. 2–3, define $Z_G(\gamma)$ by fixed points and
$G_\gamma$ as its neutral component. In the chart $\gamma=p\theta$, the
index $[Z_G(\gamma;F):G_\gamma(F)]$ in I.2.4, pp. 34–35, is therefore the
cardinality of the coset set above. This algebraic identification needs
neither strong regularity nor a choice of measures. The registered PDF
`moeglin-waldspurger-2016-twisted-stabilization-1` has SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
