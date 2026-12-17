# Rational points of the pinned centre

Let $G$ be split pinned over a field $K$ and let $Z\to G$ represent its
scheme-theoretic centre. The based datum `datumOfPinning` uses the given
character and cocharacter lattices of the pinned torus. Write $X$ for the
character lattice and $Q$ for the integral span of the roots.

`PinnedCentrePointsStatement` gives a bijection from $\operatorname{Hom}(X/Q,K^\times)$
to $Z(K)$. For a parameter $\chi$, the image in $G(K)$ factors through a
torus point at which each $m\in X$ has value $\chi(m+Q)$.

This is the rational point form of the description of the centre as the
common kernel of the roots. It supplies the constant points for the boundary
calculation in Ngô, §3.9. The quotient uses the entire root lattice, without
saturating it.
