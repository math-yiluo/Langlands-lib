# The rational parabolic action on the orbit filtration

`RaoParabolicStatement` states the group action and modular character
facts needed for [the orbit polynomial](RaoForms.md). They address the
relative invariance needed to use the Lie algebra density of Arthur,
*The local behaviour of weighted orbital integrals*, §5, p. 246, for
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–195. This is a derived statement about the actual
dynamic parabolic. This file contains no proof.

Let $G$ be a smooth affine group over a nonarchimedean local field $F$
of characteristic zero and $\chi$ a rational cocharacter. Write $Q$ for
the subgroup of $G(F)$ given by the dynamic parabolic of $\chi$.
Write $W_n$ for the sum of the adjoint weight spaces of weights at least
$n$ in the rational Lie algebra. The statement uses the rational point
topology and the affine model of the parabolic. It gives the following
results.

* The differential of the parabolic inclusion has image $W_0$. This is
  the nonnegative part in the [dynamic Lie algebra description](../../GroupScheme/Dynamic/LieStatement.md).
* The subgroup $Q$ is closed. For $q\in Q$, the map $\operatorname{Ad}(q^{-1})$
  carries each $W_n$ onto itself. Indeed $\chi(t)q^{-1}\chi(t)^{-1}$
  admits a limit as $t$ tends to zero. On an input of weight $m$, the
  output component of weight $j$ of its adjoint action is scaled by
  $t^{j-m}$. Existence of the limit excludes nonzero components of weight
  $j<m$. Applying this also to $q$ gives equality.
* There is a linear automorphism $S$ of $W_0$ acting as
  $\operatorname{Ad}(q^{-1})$, with
  $$
    \Delta_Q(q)=|\det S|_F^{-1}.
  $$
  The absolute value is residue normalized. Mathlib defines $\Delta_Q(q)$
  by the pushforward of left Haar measure under right translation by $q$.
  Composing this map with left translation by $q^{-1}$ preserves its
  measure factor and gives right conjugation with differential $S$.
  The [ultrametric adjoint bound](../../Global/LocalModularCharacter/AdjointBound.md)
  at $q$ and $q^{-1}$ gives the two inequalities, using the
  [Haar normalization](../../HarmonicAnalysis/HaarAbsoluteValueComparison.md).
