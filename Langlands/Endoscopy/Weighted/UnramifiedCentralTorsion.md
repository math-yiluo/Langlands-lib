# Integral central torsion over the maximal unramified extension

Let $G$ be connected reductive over a nonarchimedean local field $F$
of characteristic zero, and $\mathcal G$ a reductive integral model.
Write $p$ for the residue characteristic. `UnramifiedCentralTorsionStatement`
says that if $z$ is central in $G(F^{\rm sep})$ and $z^r=1$ for some
$r>0$ prime to $p$, then
$$
   z\in\mathcal G(\mathcal O_{F^{\rm nr}})\subset G(F^{\rm sep}).
$$
The inclusion is interpreted using `unramifiedUnit`.

This isolates the central inclusion in Waldspurger, *L’endoscopie
tordue n’est pas si tordue*, manuscript §5.6 (1), p. 65. It is used
in §5.7 (3), p. 67, for the component calculation behind the surviving
classes in *À propos du lemme fondamental pondéré tordu*, §5.4, p. 153.
The geometric center lies in the generic fiber of a maximal torus
split over the strictly Henselian unramified integers. Its coordinates
at $z$ are $r$-th roots of unity, which are units defined over the
unramified extension because $p$ does not divide $r$. This explains
the role of the reductive model and the exponent condition.
