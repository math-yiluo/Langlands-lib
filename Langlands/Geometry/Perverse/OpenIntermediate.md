# Intermediate extension for an open immersion

Let $j:U\hookrightarrow X$ be an open immersion into a finite-type
scheme over a finite field or its algebraic closure. Fix a prime $\ell$
different from the characteristic. `OpenIntermediateStatement` concerns
the middle hearts in `Basic` for the bounded constructible pro-étale
categories on these schemes. The functor $J$ is the restriction of
derived pullback along $j$.

The statement gives $I$ from the heart on $U$ to that on $X$ satisfying
`IsOpenIntermediate J I`. For adjoints $L\dashv J\dashv R$ with
invertible unit on the left and invertible counit on the right, the
presentation is an objectwise epimorphism $L\to I$ followed by a
monomorphism $I\to R$. The composite corresponds to the identity on
$U$ by adjunction. This is the image definition of $j_{!*}$.

The properties in `IsIntermediateExtension` give $JI\simeq 1$, full
faithfulness and preservation of simple objects. The essential image
consists of objects admitting only zero maps to or from objects with
zero restriction. For an object with nonzero restriction, simplicity is
equivalent to this boundary condition together with simplicity of the
restriction.

This specializes the abelian construction of Beilinson, Bernstein and
Deligne, *Faisceaux pervers* (1982), 1.4.17.1, 1.4.21–22 and 1.4.25–26,
pp. 52–55, to `restrictHeart` in `OpenHeart`.
