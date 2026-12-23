# The central Weil class of a twisted two-term pair

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II,
X.9, pp. 1252–1253, use the image of $\delta$ in
$H^{1,0}(W_F;\widehat T\to \widehat T/Z(\widehat G))$
identified with $H^1(W_F;Z(\widehat G))$. The equation for a lift in the
proof of (ii) on p. 1252 gives the following description of this image.

Let $W$ act through a continuous homomorphism $q$ into a discrete group
$\Gamma$, acting on the root datum by $\sigma$ commuting with the twist.
Represent a class of `TwistedTerms.terms` by $(u,b)$ and lift $b$ to
$t\in\widehat T$. The relation `Image` asks that a representative of the
central class have value
$$
(1-\widehat\theta)u(g)\,t\,\bigl(\sigma(q(g))t\bigr)^{-1}.
$$
Here `DualTwist.reduced` computes the first factor on the quotient by the
connected fixed torus. The target `Endoscopy.MW.CentralH1` uses the full
dual centre, including its finite part, and coordinatewise continuity.

`Statement` asserts that this relation gives exactly one central class for
each source class. For every representative of the central class and every
continuous homomorphism $j:L\to W$, its pullback represents the image of
the localized pair. In particular the statement applies before quotienting
by everywhere locally trivial classes. Passing to an automorphic character
requires the character correspondence separately.
