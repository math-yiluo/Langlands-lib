# Nilpotent tensors and joint germs of products

For a finite set of places \(V\), take pinned local groups \(P_v\), local
orbital rows \(R_v\) and a `NilParameter` at each place. Let \(a\) be a
finitely supported family of complex coefficients indexed by families \(f\)
of local Lie algebra tests. Its function `lieSum` on the product is
\[
  H_a(Y)=\sum_f a_f\prod_{v\in V} f_v(Y_v).
\]
For a tensor \(x\) of nilpotent distributions in the local stable duals,
`nilSum` pairs the same coefficients with the product evaluations of \(x\).
On a pure tensor this gives
\[
  \sum_f a_f\prod_{v\in V} x_v([f_v]).
\]

`NonstandardProductGermStatement` asserts that this pairing is zero if
\(H_a\) vanishes on a neighborhood of each tuple of nilpotent elements.
The neighborhoods may depend on the tuple. The hypothesis concerns the
sum and permits cancellation among its summands.

This is a derived support lemma for the local nilpotent comparison in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.6 (4)–(5), pp. 698–699. It allows the use of finite linear
combinations when passing from descended tests to germs as in VII.5.9,
p. 831, and VII.9.7, p. 932. The existence of the local parameters is
an input.
