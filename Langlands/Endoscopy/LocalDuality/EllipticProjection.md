# Surjectivity via an elliptic maximal torus

`EllipticProjectionStatement` assumes `TorusFundamentalStatement`. Its first
conclusion, `EllipticProjection`, applies over a field with separable closure.
An elliptic maximal torus $T$ of a connected reductive group $G$ induces a
surjection on torsion coinvariants of algebraic fundamental groups.

To see the role of ellipticity, let $U$ be the inverse image of $T$ in the
simply connected cover of the derived group. Passage to Galois coinvariants
gives a right exact sequence

$$
X_*(U)_\Gamma \longrightarrow X_*(T)_\Gamma \longrightarrow
\pi_1(G)_\Gamma \longrightarrow 0.
$$

The Galois action on cocharacters factors through a finite group. The norm
sum for that group lands in the invariants of $X_*(U)$, hence vanishes. Its
order therefore kills $X_*(U)_\Gamma$. Every lift of a torsion class in the
last term is then torsion. The torus comparison identifies the resulting map
with the one induced by inclusion, including the change of presentation of
$\pi_1(G)$.

The second conclusion assumes local existence of elliptic maximal tori for
quasi-split groups, torus duality and the normalized natural injection
`ReductiveInvariant`. It gives `ReductiveSurjectivity` for quasi-split groups
over nonarchimedean local fields. A torsion lift is realized on the torus by
torus duality and its cohomology class maps to the required class on $G$.
This adapts the elliptic torus step in Kottwitz, *Stable trace formula.
Elliptic singular terms* (1986), proof of Theorem 1.2, p. 370. The source
uses the $p$-adic case. The reduction here includes positive characteristic
and uses explicit existence and duality hypotheses.
