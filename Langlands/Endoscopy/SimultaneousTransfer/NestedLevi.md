# Transitivity for nested twisted Levi subgroups

Use the normalized restrictions of [LocalCoordinates](LocalCoordinates.md)
in fixed Haar coordinates. The calculation is a consequence of the
regular orbital identities in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.3.1, pp. 56–57. It applies to
successive restrictions as in the filtration of I.4.12, p. 97.

Let $N\to M\to G$ be two twisted Levi embeddings, and give a direct
embedding $N\to G$. The condition `LeviCoordinates.Nested` requires the
same composite on group schemes and the same map of twisted rational
points, including the translation of the origin. A point of $N$ strongly
regular in both $N$ and $G$ gives a strongly regular point
`Nested.intermediate` of $M$.

To see this, `fixed_le_levi` uses the invariant central cocharacter of
[LeviCentralizer](LeviCentralizer.md) defining the parabolic for the
direct embedding. It factors through the full twisted centralizer in $G$.
By commutativity of this centralizer, all of its points over every test
scheme centralize the cocharacter. Its centralizer is $N$. The fixed
subgroup functor in $M$ maps into that in $G$, so by cancellation of the
closed immersion it too lies in $N$. Now `Nested.regular` uses the
regularity criterion of [LeviSeparation](LeviSeparation.md), which
transports semisimplicity and represents the intermediate fixed subgroup
by the centralizer model in $N$.

In characteristic zero over a nonarchimedean local field with `DescentLaws`,
`SourceLevi.constant_nested` identifies the successive constant terms on
the source quotient with the direct constant term. On stable quotients,
`TargetLevi.restrict_nested` gives the same equality when the upstairs
auxiliary embeddings are nested. In each case evaluate the two sides at
the common regular points of the direct embedding. Intermediate
regularity permits evaluating both successive restrictions there, and
the resulting two ambient points agree. Separation for the direct
embedding gives equality of classes. This argument uses the measure and
character compatibilities of each embedding individually.
