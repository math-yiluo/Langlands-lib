# Comparison of elliptic inducing models

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, p. 429, associate a twisted representation to an elliptic triple, with a circle action on the lift. The point operator in Waldspurger, *La formule des traces locale tordue*, §2.8, p. 41, uses transport and an ordinary change of parabolic. `EllipticComparisonStatement` is a derived independence result for the projectively specified change of parabolic used by `EllipticRealization`.

Assume `Induction.DiscreteParabolicChangeStatement` and the real group hypotheses `IsConnectedRealPoints` and `IsInnerType`. Let $M,N$ be two realizations of the same normalizer lift. Their inducing parabolics may differ. `M.IsChange N J` means that the unitary intertwiner $J$ between the ordinary inductions specializes strongly along every simultaneous imaginary line in the sense of `Induction.IsLimitIntertwiner`.

Such a $J$ exists. There is exactly one $a\in S^1$ satisfying `M.Compares N a`, namely

$$
T_N Jx = a\,J T_M x
$$

for every such $J$ and every vector $x$, with $T_M,T_N$ the two point operators. For every common measure and height and any two corresponding character families $D,E$, this same $a$ satisfies

$$
E(z)(f)=a\,D(z)(f)
$$

for every complex twist $z$ and every smooth compactly supported test function $f$. Uniqueness concerns the point operators and does not require a nonvanishing character. With the projective specification of the ordinary changes the conclusion allows a phase even for a single fixed lift.
