# Reduction of a parabolic differential system to the Levi center

`ParabolicPair.parabolicDifferentialVanishing` proves
`ParabolicDifferentialVanishingStatement`. It implements a version of the
finite-module argument of Harish-Chandra, *Discrete series for semisimple Lie
groups II*, Acta Math. 116 (1966), Lemma 64, printed p. 76.

The Levi Lie algebra commutes with the split part. Extending this identity to
complex scalars and applying `LieCasimir.ι_mem_center_of_lie_eq_zero` puts the
split generator in the Levi enveloping center. Separately, complex span induction
extends the given nilradical vanishing to complex generators, and another span
induction gives vanishing on the entire right ideal they generate.

Let $p$ be the finite projection of `realParabolicCenterProjectionFinite` and
$j$ the map from the Levi center into the ambient enveloping algebra. For every
$z\in I$ and $a\in U$, the difference $(z-j(p(z)))a$ lies in that right ideal.
Thus $L(j(p(z))a)=L(za)=0$.

Fix $b\in U$. The family $T(x)=L(j(x)b)$ on the Levi center kills the extension
of $I$ by the preceding equality with $a=j(x)b$. Differentiation of $T$ acts by
multiplication by the split generator minus $c$ times the unit, and both limits
are inherited from $L$. `finiteAlgebraDifferentialVanishing` gives $T=0$.
Evaluation at the unit gives $L(b)=0$ for every $b$.
