# Admissibility and centralizer intersections

`DescendantLevelsStatement` formulates the local conclusions used by James
Arthur, *A stable trace formula II. Global descent formulas*, §1, pp. 12–13,
(1.5) and the paragraph that follows (`arthur-stable-trace-formula-II`,
SHA-256 `1d5eab1934e698ac25225d1d2f8cc7d72cc7df258c73861b4bd8d04fbc2b5e50`).
The coefficient test is that of *A stable trace formula I. General expansions*,
§1, pp. 15–17 (`arthur-stable-trace-formula-I`, SHA-256
`16d531cfb5fec53364b51b35fa2fa63b333d768f393af9b486393261179b17cb`).
The local argument is based on Robert Kottwitz, *Stable trace formula:
elliptic singular terms*, Proposition 7.1, pp. 385–387
(`kottwitz-1986-elliptic-singular-terms`, SHA-256
`149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`).

Let $F$ be a number field and $q:G\to Q$ a quotient of connected reductive
$F$-groups by a central induced torus. Take a semisimple $x\in Q(F)$ and put
$H=q^{-1}(C_Q(x)^\circ)$ with inclusion $j$. Suppose $K_v$ is hyperspecial
at every finite place outside the finite set $S$ and the singleton obtained
by localizing the generalized Weyl polynomial of $x$ at $S$ is admissible.
This includes all infinite places in $S$. For an adèle $g\in G(\mathbb A)$,
`CarriesOutside` means that $q(g_v)xq(g_v)^{-1}\in q(K_v)$ at each $v\notin S$.

The assertion for every such $g$ is that the Weyl polynomial is integral
outside $S$, its lowest nonzero coefficient is a unit there, and the levels

$$
 K_{x,v}(g)=\{u\in H(F_v)\mid g_v j(u)g_v^{-1}\in K_v\}
$$

are hyperspecial there. For any other such $g'$ and each $v\notin S$,
`FactorsAt` asks for a factorization $g'_v=k g_v j(a)$ with $k\in K_v$,
$a\in H(F_v)$. By `FactorsAt.conjugate`, proved here using
`descendantLevels_change`, this gives conjugacy of the intersections in
$H(F_v)$. The choice of $a$ is local. The separate lemma
`CentralQuotient.carriesOutside_of_weight` uses `invariantWeight_ne_zero_iff`
and `CentralQuotient.exists_conjugator` to choose $g$ with finite support if
the weight is nonzero and $x$ already belongs to the projected levels at
almost every place. The assertion about the intersections itself needs no
ellipticity assumption.

## Origin of the formulation

For a semisimple integral lift in $K_v$, the adjoint eigenvalues are units.
The trailing coefficient of the polynomial for $\operatorname{Ad}(x)-1$
is, up to sign, the product of the nonzero root differences $1-\alpha(x)$.
Integrality of the polynomial makes the unit test in admissibility applicable.
A product of integral nonzero differences is a unit only when every factor
is a unit. This is the root condition in Proposition 7.1. A central lift
changes only the multiplicity of the zero eigenvalue. The connected
centralizer of the lift gives the preimage of the neutral centralizer.

The factorization is the form of the change-of-choice argument suggested by
the proof of Proposition 7.1. One may lift to an unramified $z$-extension
with a hyperspecial subgroup mapping onto $K_v$. For the two conjugators one
uses the **same** semisimple lift, chosen integral after the first conjugation.
After the second conjugation an apparent central discrepancy with an integral
lift is bounded, since the two lifts are bounded and differ by a central element.
Thus it lies in the hyperspecial subgroup. Conjugacy by the integral subgroup
upstairs leaves a factor in the connected centralizer, which projects into
$H$. This explains why the right factor in the formulation belongs to the
neutral preimage even for disconnected full centralizers. These local
arguments motivate the statement and are not proved in this module.
