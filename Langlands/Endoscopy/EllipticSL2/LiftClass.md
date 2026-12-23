# Cohomology coordinates for the elliptic SL₂ root cover

Let $E=F(\omega)$ with $\omega^2=d$ nonsquare over a field of characteristic
zero. Write $S$ for the norm-one torus and $K$ for a separable closure.
This is a calculation in the model of `RootCover` and `RootBoundary`, based
on Kaletha, *Covers of reductive groups and functoriality*, (4.3.3)–(4.3.4)
and the proof of Proposition 4.5.1, and Langlands and Shelstad, *On the
definition of transfer factors*, §2.3.

`scalarBoundaryEquiv` is the norm boundary isomorphism
$\partial:F^\times/N(E^\times)\to H^1(F,S)$, with cohomology taken over
$K$. The inverse of `rootEquiv` writes a lift as the section at $z\in S(F)$
times the kernel element of a scalar $u$. Applying $\partial$ in the second
coordinate gives the group isomorphism `rootClassEquiv`. The first coordinate
is the projection and the second is `liftClass`, equal to $\partial(u)$.

Assume `LocalClasses d`. For a matching matrix $\delta$, put $b=\delta_{01}$
and $y=\operatorname{im}(z)$, both nonzero. For pinning scale $t$,
`pinnedClass` is $\partial(-bt)$ times `liftClass`. To identify it with
`rootBoundary`, take a representative $x=zu$ of the lift. Its imaginary
coordinate is $yu$. The ratio of the scalars defining the two classes is

$$
\frac{4d(yu)t}{b/y}\frac{1}{-btu}
= -d(2y/b)^2 = N_{E/F}(2\omega y/b).
$$

`entry_ratio_norm` supplies this witness, and `rootBoundary_entry` applies
the quotient criterion and multiplicativity of the boundary. Consequently
`pinnedClass` uses neither an embedding of $E$ nor a representative of the
lift. Scaling the pinning by $a$ or translating the lift by the kernel
element of $a$ multiplies this class by $\partial(a)$ in either case.

Over a nonarchimedean local field, `liftClass_pairing` evaluates the quadratic
dual point on `liftClass` by comparing its boundary with the identity class.
The value is `liftSign`. For `pinnedClass_pairing` choose any representative
and apply `rootBoundary_pairing` to obtain precisely `pinnedRoot` after
coercion to $\mathbb C$.
