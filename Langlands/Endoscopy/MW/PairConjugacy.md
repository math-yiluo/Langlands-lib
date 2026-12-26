# Rational conjugacy of parabolic pairs

Let $G$ be a connected reductive group over a field $F$. Suppose $(P,M)$ and $(Q,N)$ are parabolic pairs defined over $F$, with their chosen rational Levi factors. If $P$ and $Q$ are conjugate over an algebraic closure, `PairConjugacyStatement` asserts the existence of a single element of $G(F)$ carrying $P$ to $Q$ and $M$ to $N$ by conjugation. `RelativeLevi.IsRangeConjugator` tests subgroup membership after every further pullback.

This gives the rational conjugacy used in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.3.5, p. 65, proof of (1). There $F=\mathbb R$ and the pairs are already geometrically conjugate. The formulation here allows an arbitrary field and uses only geometric conjugacy of the parabolics. It follows by rational conjugacy of minimal parabolics, geometric Borel conjugacy inside a parabolic and rational conjugacy of Levi factors.
