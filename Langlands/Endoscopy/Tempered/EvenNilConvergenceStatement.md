# Even orthogonal nilpotent orbital integrals

`Langlands.Endoscopy.EvenOrthogonal.EvenNilConvergenceStatement` supplies
convergence and a distribution for each nilpotent orbit in the even orthogonal
case of the local character expansion relevant to [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. It is a derived result about the orbital integral
terms, independent of any character expansion assertion.

Fix a prime $p$, a `PadicField` $K$ in universe zero with topological data $T$,
and write $F$ for its carrier. For $m\ge0$ and $d\in F^\times$, let $G$ be
`Generic.evenPoints m d`, the determinant-one isometries of the sum of $m$
hyperbolic planes and $\langle 2,-2d\rangle$. Let $Y$ be its matrix Lie
algebra `lieSpace m d`, with action `Generic.evenAdjoint m d`. Take Borel
measurable structure and a Haar measure $dg$ on $G$. Fix $x\in Y$ with
nilpotent underlying matrix and write $H$ for its stabilizer.

There exists a distribution on $Y$ satisfying `Generic.QuotientOrbital dg x`.
Moreover, use Borel measurable structures on $H$ and $H\backslash G$, with
measurable multiplication on $H$. For every right-invariant Haar measure $dh$
on $H$ and quotient measure $\nu$ compatible with $dg,dh$, the orbit function
$Hg\mapsto f(g^{-1}\cdot x)$ is integrable against $\nu$ for every
Schwartz–Bruhat test $f$ on $Y$. There is a distribution taking each such
$f$ to this integral with that same $\nu$.
