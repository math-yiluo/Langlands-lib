# Equisingular real weighted orbital integrals on almost compact tests

Fix a real Levi point $p$ whose neutral algebraic centralizer identifies
with the ambient neutral centralizer of $D(p)$, and a continuous unitary
character $\omega$. Give the ambient real group a finite-dimensional Lie
group structure for its real point topology. Use the Haar measures on the
ambient group and the real points of the neutral Levi centralizer to form
the quotient measure $\nu$ via `X.measures`.

`EquisingularExtensionStatement` asserts that `equisingularJ` is a
continuous linear form $J$ for `testTopology`. For each shifted logarithmic
height $H$ defined by a finite list of twist-invariant rational characters,
$H$ is smooth and $J$ has a unique continuous linear extension $L$ for
`almostCompactTopology`. For any almost compact test $f$, the same
quotient integral converges absolutely and gives
\[
  L(f)=|D^{\widetilde G}(D(p))|^{1/2}
        \int \mathrm{equisingularDensity}(f)(q)\,d\nu(q).
\]
Here the density includes the convex hull weight and the character on the
conjugating variable, with the zero convention of `weightedOrbit` if the
character is nontrivial on the denominator. For every smooth compactly
supported height test $b$,
\[
  J((b\circ H)f)=b(H(D(p)))\,L(f).
\]
Thus a cutoff equal to one near the projected point gives the same value
regardless of the choice of cutoff.

This is the equisingular case of the extension in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, V.1.2, pp. 468–469
and V.1.3, p. 474, using the quotient formula of II.1.2, pp. 185–186.
The exact multiplier rule comes from constancy of the height on the orbit.
The statement concerns a single equisingular element with fixed measures.
