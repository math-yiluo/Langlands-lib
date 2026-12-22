# Compact circle characters and real Weil cocycles

`Cartan.CircleCocycle` is a continuous crossed homomorphism from the real Weil group to the complex units. The complex subgroup acts trivially and the other component acts by inversion. This is the action on the dual of the norm-one circle, since conjugation exchanges the two embeddings in the ratio coordinate. The quotient convention in `CircleCocycle.ratio` is $z/\bar z$. On the unit circle this is $z^2$.

`CircleCocycle.character` assigns a continuous character of the circle to a cocycle $c$. Its defining identity is

$$
  \operatorname{character}(c)(z/\bar z)=c(z) \qquad (z\in\mathbb C^\times).
$$

Here is the derivation from `Weil.Archimedean.RealWeil` and `ProductTorusDescent`. Restricting $c$ to the complex subgroup gives a character $\psi$. The relations $jz=\bar z j$ and $j^2=-1$ give $\psi(\bar z)=\psi(z)^{-1}$ and $\psi(-1)=1$. For a real unit $x$, take a complex square root $u$. Then $\bar u=\pm u$, so $\psi(u)=\psi(\bar u)$ and $\psi(x)=1$. The map `Plane.descend` for complex conjugation with anti-invariant axis $i$ now gives the continuous character. Its input is the norm-one point of the given circle coordinate. The section of `Plane.ratio` proves surjectivity of the quotient map.

`ofCharacter` extends the character composed with the ratio to a cocycle taking value one at $j$. The extra factor $-1$ in the product of two odd elements disappears under the ratio. Conjugating a cocycle by $t\in\mathbb C^\times$ leaves its restriction unchanged and multiplies its values on the other component by $t^2$. Conversely, if the descended characters agree, choose a square root of $c(j)/d(j)$ and use the two normal forms for Weil elements. Thus `cohomologous_iff` classifies conjugacy, and `existsUnique_character` gives exactly one circle character per class.

This is a direct computation for the ordinary circle, prior to the chamber correction in `ProductRealBased`. It uses no general correspondence for covering tori.
