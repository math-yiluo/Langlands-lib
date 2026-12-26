# Absolute Galois labels and continuous classical χ-cochains

`TitsParameterStatement` supplies the ordinary Langlands–Shelstad cochain
input for each side of the parameter quotient in Kaletha, *Covers of
reductive groups and functoriality*, arXiv:2209.14357v2, proof of
Proposition 4.5.1, p. 67. It combines the gauge formula of
Langlands–Shelstad Lemma 2.5.A (`ChiCochainCoboundary`) with the signed
root construction of `TitsSystem`. The Galois group here is the absolute
Galois group with its Krull topology.

Let $T$ be a torus over $F$ split over the separable closure $K$. Take a
based root pairing $P,b$ on its character and cocharacter lattices with
their usual pairing and compatible Galois actions. Write $p$ for positivity
defined by the base on the dual side. `HasTitsLabel` prescribes the value
of the cocycle $t$ at $(s,r)$ to be the product of $(-1)^\alpha$ over
roots $\alpha$ whose signs at $\alpha,s^{-1}\alpha,(sr)^{-1}\alpha$
are respectively $+,-,+$. Each factor is evaluated on the cocharacter
lattice. There is a unique such normalized locally constant cocycle.
It satisfies $t^2=1$ and a unique character of the Pontryagin dual of
the discrete cocycle group with values in $\mu_2$ represents $t$ by
evaluation. The label may be trivial.

Let $q$ be a continuous homomorphism from a topological group $W$ to the
absolute Galois group. For Weil χ-data continuous on the individual root
stabilizers and any valid choices of transversals, the classical
`chiCochain` is the character coordinate of a unique continuous
`ParameterCochain` for $t$. The parameter equation uses multiplication by
$t(q(v),q(w))$ on the right. This agrees with the inverse coboundary
convention because the label has order dividing two. Uniqueness refers
to a fixed list of choices. Existence of χ-data and transversals is outside
this statement.
