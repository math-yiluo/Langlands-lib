# Elliptic testing at a semisimple fibre

Arthur, *A stable trace formula III*, §3, p. 31, singles out the
elliptic unipotent coordinates in (3.3) when the semisimple part is
central. For the localization argument compare Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.5.3,
pp. 125–128. In the nonarchimedean case they choose a common clopen
neighbourhood in (3) and identify the local annihilator of a filtration
step with a space of induced distributions in (5).
`EllipticFibreAnnihilatorStatement` treats the elliptic step using a
finite Levi cover and the same ambient parameter for all its members.
It works over nonarchimedean local fields of characteristic zero and
allows the twist of the source space, including the identity twist.

Let $U$ be a germ centre for $X$, with parameter value $c$. Write $V$
for the tests in the orbital quotient whose regular evaluations vanish
near $c$, and $E$ for `X.elliptic`, the tests whose nonelliptic regular
evaluations vanish everywhere. Assume coherent source measures, `RowLaws`
and a finite `LeviCover` by proper Levi embeddings $R_i$. Let $C_i$ be
their normalized constant terms. Define $V_i$ in the same way as $V$
using the ambient parameter pulled back along $R_i$. Then

$$
V+E=\bigcap_i C_i^{-1}(V_i),\qquad
U.\mathrm{distributions}\cap E^\perp=\sum_i C_i^*(V_i^\perp).
$$

The second right hand side is `parabolicFibre`. Each summand uses
the whole inverse image of the parameter fibre, with no choice of
rational classes on the Levi. Thus elliptic tests detect exactly the
quotient by this sum. Applying the result to particular coordinates
requires a basis adapted to the sum.
