# Absolute convergence from a relatively invariant measure

`Langlands.Endoscopy.Tempered.OrbitConvergenceStatement` generalizes the criterion in `Langlands.HarmonicAnalysis.UnitConjugation.CocompactOrbitalMeasure` to continuous actions. It is intended to construct orbital distributions of the kind used in [AGIKMS, Appendix D.4, pp. 188–189](https://arxiv.org/abs/2410.13504v3).

Let $G$ act continuously on $X$, where both spaces are second countable, locally compact and Hausdorff and $G$ is a topological group. Fix a point $x$ with stabilizer $H$. Use Borel structures throughout, measurable multiplication on $H$, two-sided Haar measures on $G$ and $H$ and a compatible measure $\nu$ on $H\backslash G$.

Let $P$ be a closed locally compact subgroup with $P\backslash G$ compact. Suppose a nonzero measure $\sigma$ on $X$ is finite on compact sets, almost every point for $\sigma$ belongs to $Gx$, and

$$
(y\mapsto p^{-1}y)_*\sigma = \Delta_P(p)\,\sigma \qquad (p\in P),
$$

with the convention of `MeasureTheory.modularCharacter`. For example, this hypothesis allows a measure concentrated on a lower dimensional part of the orbit.

Then every Schwartz–Bruhat test $f$ on $X$ gives an integrable function $Hg\mapsto f(g^{-1}x)$ for $\nu$. The orbital integral defines an element of the algebraic dual `Distribution X`. The criterion leaves the construction of $P$ and $\sigma$ to the particular action.
