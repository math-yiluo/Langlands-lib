# Compact levels at a parabolic refinement

`ArthurRefinementOrbitsStatement` supplies the algebraic and compact tests
in the regular comparison for AGIKMS §6.2. It concerns locally compact
nonarchimedean groups. Let $Q=L U$ be an `OuterParabolic` with projection
$\pi$ to $L$. Let $S$ be a `Refinement` and write $N$ for its radical.
Thus $N=(L\cap N)U$. Use a regular section datum $C$ whose parabolic has
radical $N$. Assume $\pi$ carries $Q\cap K_C$ into $K_C$ for the compact
open subgroup of $C$.

For a second datum $B$, use the radical level of each datum, the intersection
of its radical with its specified compact subgroup. `SameLevelMass` requires
the Borel and translation invariance conditions of `Calibrated` and the same
positive finite mass on the two compact level orbits. Both conclusions below
require this hypothesis and the compact subgroup limit condition on the
radical of $B$.

* Suppose $L\simeq W\times H$, with $B$ on $H$ and radical $N_H$. Assume
  the intersection $L\cap N$ corresponds to $\{1\}\times N_H$ and the
  inclusion of $N_H$ identifies membership in $K_B$ with membership in
  $K_C$. Then `LeviInsertion.Tests` holds for this product Levi. This applies
  to the merged general linear block and to the inner stage.
* For the outer reflection take $B$ on the same group with radical $U$.
  Suppose the inverse representative of $C$ differs from the inverse
  representative $a^{-1}$ of $B$ by a left factor in the parabolic of $C$.
  Assume $a^{-1}Ua\cap Q=\{1\}$ and $a^{-1}(L\cap N)a\subset N$, and that
  $K_C$ and $K_B$ agree on $U$. Then $U\subset N$ and `OrbitData` holds for
  the identity homomorphism.

These tests use the fixed compact levels. Scale, the position of the outer
representative and the inner Levi coordinates remain explicit hypotheses.
