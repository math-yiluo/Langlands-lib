# Changing the representative in global rigid cohomology

T. Kaletha, *Global rigid inner forms* (2018), §3.6, explains why
changing the extension representing a fixed class does not affect
rigid cohomology. Let $e:E\to D$ be an isomorphism of representatives
inducing the identity on the band $P(\bar F)$ and the Galois group.

`PExtension.Iso.pullCocycle` precomposes a cocycle $z$ on $D$ with
$e$. It remains locally constant, and the action used in the cocycle
identity is unchanged because $e$ preserves projection. Its restriction
to the band is unchanged because $e$ preserves inclusion. This also
preserves the condition that the restriction takes values in $Z$.
A change by a coboundary pulls back to the change by the same element.
The induced map on classes has inverse given by pullback along $e^{-1}$,
which defines `pullEquiv`.

Pullback preserves the distinguished point and commutes with maps of
coefficient pairs, inflation, and restriction for central $Z$.
For a localizing map $L$ into $E$, `pushLocalizingMap` forms $e\circ L$.
Localizing $e^*z$ along $L$ and localizing $z$ along $e\circ L$ give
the same class by evaluation on representatives.

Assume `GlobalBandH1Vanishes` as in Proposition 3.4.6. For a second
comparison $f$, `Iso.conjugate` gives a single $p\in P(\bar F)$
with $f(x)=i_D(p)^{-1}e(x)i_D(p)$. The cocycle identity gives
$$
(f^*z)(x)=z(i_D(p))^{-1}(e^*z)(x)\,\pi_E(x)\bigl(z(i_D(p))\bigr).
$$
Here $\pi_E(x)$ acts on the last factor. The coboundary is given by
an element of $Z$, so the two pullbacks agree on classes.
`PExtension.Represents.compareH1` chooses one comparison using
`GerbeComparison`. Under the same vanishing hypothesis it agrees with
pullback along every comparison. Contravariant composition of pullbacks
then gives transitivity. The self-comparison is an idempotent
equivalence, hence the identity.
