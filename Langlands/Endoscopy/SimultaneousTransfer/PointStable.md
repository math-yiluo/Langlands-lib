# Stable orbital integration on the trivial group scheme

`PointTarget.space F` realizes the target of the inversion example as a
[stable space](LocalCoordinates.md) over a nonarchimedean local field $F$.
The auxiliary extension is the [identity extension](TrivialAuxiliary.md)
of the trivial group scheme. This specializes the [stable orbital
integrals](Stable.md) of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.2.1 pp. 27–28 and I.2.4 pp. 34–35.

The auxiliary character is trivial. The rational point group and the
neutral subgroup each carry counting measure. Since the point group has
one element, the neutral subgroup is trivial and the quotient measure
is the unit mass at the identity coset. `masses` verifies the quotient
integration rule by transport of the point mass along the homeomorphism
for the trivial subgroup. Integration against this measure converges for
every auxiliary test. All regular points coincide. The identity isomorphism
therefore gives the measure comparisons under conjugation and central
translation. Every continuous group isomorphism of the neutral subgroup
is the identity, which also proves compatibility under torus transport.

The differential is the identity because there is only one point on
each test scheme, including the dual numbers. The kernel of one minus
this differential is the whole Lie algebra. Its quotient is zero, so
the determinant there and the square root of the discriminant are one.
The single orbit integral is consequently $f(1)$. The stable sum has one
term, giving `orbital`.

`evaluate` is the linear equivalence from the stable orbital quotient
to $\mathbf C$. Injectivity follows from separation by the regular orbital
family, whose sole coordinate is evaluation at one. For $z\in\mathbf C$
the constant function with value $z$ has projected support in the compact
singleton and transforms by the trivial character. Its class gives the
inverse by `evaluate_symm`.
