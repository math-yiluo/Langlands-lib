# Convergence by central translation at a strongly regular point

`realFullRegular` proves `RealFullRegularStatement`. The limits are those
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), II.1.2(2), p. 186 and II.1.5(1), p. 194, in the full-Levi
case of V.1.3, p. 474. The argument uses the equisingular integral of
II.1.2, pp. 185–186, and the ordinary absolute integrability supplied by
`ArchIntegrals.SourceConverges`.

## Neutral subgroup, Haar measure and value at zero

Both models represent the fixed subgroup of the same twisted adjoint
automorphism. Thus their algebraic identity components have the same
image on real points. Pull the prescribed neutral Haar measure back by
the continuous group isomorphism in `X.measures`. Its pushforward is
the original measure. Uniqueness for the Weil formula then identifies
the two quotient measures.

The relative space is zero since every vector in it is perpendicular
to itself. Orthonormal coordinates identify its Euclidean volume with
the Dirac mass at zero. In `zero_source`, `realFullLimit` evaluates
the modified sum at zero as an equisingular integral. Comparing the
integrands on quotient representatives transfers this integral to the
regular model, including the case of vanishing due to the character.
`realUnitWeight` then gives `ArchIntegrals.source` with relative mass
one. This retains the discriminant square root and the rational component
index when the integral is written over the full stabilizer.

## Translation and domination

Write \(a_H=X.\mathrm{exp}(H)\) and \(f_H(y)=f(a_Hy)\). Conjugation by
\(a_H\) fixes every real point. Zariski density for a connected reductive
group over the infinite field \(\mathbb R\), reducedness and separatedness
make this conjugation the identity as a scheme morphism. Hence the
adjoint differential, and thus the discriminant factor, is unchanged
on replacing \(p\) by \(a_Hp\). All Levi indices have the initial
space and their correction is one. Twisted conjugation commutes with
the translation, so termwise comparison gives
\[
  \mathrm{mwSum}(p,f,H)=\mathrm{mwSum}(p,f_H,0)=I(p,f_H),
  \qquad I(p,g)=\texttt{ArchIntegrals.source}(p,g).
\]

Take a smooth compact cutoff equal to one on the compact image of
\(\overline B(0,1)\times\operatorname{tsupp}(f)\) by
\((H,y)\mapsto a_H^{-1}y\). A nonnegative uniform bound for \(|f|\)
times the absolute value of this cutoff dominates all nearby translates.
The corresponding bound on the full stabilizer quotient is integrable
by `SourceConverges` applied to the cutoff. Pointwise convergence follows
from continuity and \(a_0=1\). Dominated convergence gives the limit
\(I(p,f)\) along the neighborhood filter at zero and thus along the
regular approach. Finally `realFullLimit` identifies the two sums as
functions and evaluates both limit operators at this genuine limit.
