# The almost compact pairing on geometric distributions

The passage to geometric distributions in Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 2, VIII.4.4, pp. 976–977, uses local
representability by compact classes. `EpsilonEvaluationStatement` supplies
the corresponding pairing and ordinary germ identity in the height model
of VIII.1.4.

`Parameters.IsEvaluation` requires that at a semisimple parameter $y$ the
value on an almost compact class $x$ be computed by its compact component
at the height of $y$. Only geometric distributions matter. A linear
extension to the full algebraic dual allows use of the representatives of
linear germs in `Weighted.Germs`. There is no uniqueness assertion for the
values outside the geometric subspace.

`EvaluationStatement` asserts existence and gives a formula independent of
the extension on geometric distributions. For $\delta$ supported over the
whole parameter space (a finite sum of distributions at individual classes),
the linear forms $\delta\circ\operatorname{component}_a$ have finite support
in $a$, and their sum is $R(\delta)$. This agrees with $\delta$ on compact
classes. It recovers the almost compact orbital evaluation for each regular
index.

`EvaluationGermStatement` uses the ordinary Shalika laws of II.2.1–2. For
fixed $x$ and $y$, replacing a nearby distribution by its ordinary Shalika
projection at $y$ preserves its value on $x$. Here proximity is measured by
`nearClasses`, so the assertion applies to the full subspace supported over
some neighborhood of $y$. This is the germ property needed to apply the
lifting implication of `LocalDefectStatement`.
