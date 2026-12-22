# Evaluation cup on a two-term torus complex

This is a cochain calculation for the local pairing used in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue* I, I.6.3(13). We use the
positive convention of `LocalDuality.ExponentialCup`, placing the integral
dual on the left. The calculation ends in abstract group cohomology, before
applying a local invariant map.

Let \(X=[U\xrightarrow{d}V]\) and let \(M\) be the multiplicative coefficient
module. In `TorusCupBoundary`, \(b_g(u)\) includes transport of \(u\) by
\(g\), and \(c_{g,h}(v)\) includes transport of \(v\) by \(gh\).
The identities `first` and `second` express the total cocycle equations
in these coordinates. For a cycle \((x,v)\) of \(X\), `cup` is
\[
  (g,h)\longmapsto b_g(x_h)c_{g,h}(v).
\]
Expanding the two-cocycle identity, `cup_cycle` combines
\(c_{g,h}(d x_k)c_{g,h}(v)\) into \(c_{g,h}(k v)\) and uses `second`.
Multiplication of cycles gives pointwise multiplication of cups.

For the boundary of \(a\in U\), `cup_boundary` gives the primitive
\(g\mapsto b_g(a)^{-1}\). For a change of integral dual representative
as in `Change`, `Change.cup_div` gives the primitive
\(g\mapsto m(x_g)l_g(v)\) for the ratio of new to old cups. Substituting
the equations for the change cancels the evaluations on \(g x_h\) and
\(h v\). Thus `value_change` and `Change.value_eq` give equality in
\(H^2(\Gamma,M)\) under the respective changes.
