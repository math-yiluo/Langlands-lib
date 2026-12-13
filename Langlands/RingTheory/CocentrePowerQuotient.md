# Minimal quotients preserving cocentre classes of powers

For an element $a$ of a ring and $p$ a natural number, consider the classes
of $a^{p^n}$ in the additive cocentre as $n$ ranges over the natural numbers.
Suppose that none of these classes is zero. Then there is a quotient ring
where this remains true and every nonzero two-sided ideal contains a
representative of at least one of the classes. This pair of conditions is
`TwistedCocentre.IsMinimalPowerQuotient` for the image of $a$.

The argument is an elementary application of Zorn's lemma to two-sided
ideals avoiding representatives of all these classes. The union of a
nonempty chain again avoids them. To see the effect of quotienting, lift
commutators of residue classes to commutators in the ring. Thus the class
of an element dies in the quotient precisely when the original class has a
representative in the ideal. Now take a maximal avoiding ideal and apply
maximality to the inverse images of nonzero ideals of the quotient.

In particular, for each nonzero central $t$ one can take a representative
of the form $tb$ by using the principal ideal. If $p$ is prime and the ring
has characteristic $p$, no nonzero two-sided ideal of the minimal quotient
can consist entirely of nilpotents. A nilpotent representative would give
zero after sufficiently many applications of the additive Frobenius from
`CocentreFrobenius`, contradicting the nonvanishing of the later classes.
