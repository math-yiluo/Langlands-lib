# Unitary nilpotent orbital integrals

`Langlands.Endoscopy.UnitaryRegular.UnitaryNilConvergenceStatement` supplies
convergence and a distribution for each nilpotent orbit in the unitary
case of the local character expansion relevant to [AGIKMS v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.4, pp. 188–189. It is a derived result about the orbital integral
terms, independent of any character expansion assertion.

Fix a nonarchimedean local field $F$ of characteristic zero and a nonsquare
$a\in F^\times$. Equip $E=F[\sqrt{a}]$ with the spectral norm. For $n\ge0$
let $G$ be `groupOf (conjugation a) n`, the isometry group of the signed
antidiagonal form. Let $Y$ be the rational matrix Lie algebra `lieSpace a n`,
with action `Generic.unitaryAdjoint a n`. Take Borel
measurable structure and a Haar measure $dg$ on $G$. Fix $x\in Y$ with
nilpotent underlying matrix and write $H$ for its stabilizer.

There exists a distribution on $Y$ satisfying `Generic.QuotientOrbital dg x`.
Moreover, use Borel measurable structures on $H$ and $H\backslash G$, with
measurable multiplication on $H$. For every right-invariant Haar measure $dh$
on $H$ and quotient measure $\nu$ compatible with $dg,dh$, the orbit function
$Hg\mapsto f(g^{-1}\cdot x)$ is integrable against $\nu$ for every
Schwartz–Bruhat test $f$ on $Y$. There is a distribution taking each such
$f$ to this integral with that same $\nu$.
