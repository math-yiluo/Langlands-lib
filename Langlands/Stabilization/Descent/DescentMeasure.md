# From the obstruction index to the first Tamagawa quotient

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.11–12, pp. 900–907, identify the order of the homogeneous
parameter group with an adelic index, then calculate the ratio to the
number of rational orbits. `DescentMeasureStatement` connects the index
in `DescentObstruction.Criterion` to the restricted product used for
the measure computation. It takes the results on parameter count,
product measure, quotient measure and volume as premises.

Let \(V\) contain the infinite places. Put \(A=\prod'_v(J_v,K_v)\)
and let \(L\) consist of the everywhere integral elements of \(A\)
equal to one at \(V\). The first assertion identifies the product of
the \(K_v\) at finite places outside \(V\) with \(L\), preserving
each outside coordinate. Write \(N\) for the subgroup of \(Q\) generated
by the images of \(q_1,q_2,q_3\) and assume it has finite index.

* `Diagram` gives the two successive cokernel maps from \(Q\) to \(E\),
  the surjections onto the outside integral groups, and compatibility
  of \(q_3\) with \(g:A\to E\) as in VII.7.11(5), pp. 902–903. The
  second assertion is an isomorphism \(Q/N\simeq E/g(L)\).
* `Fibres` records exactness at \(A\), surjectivity and equal fibres
  for the map from the orbit set \(\Omega\) to the preimage of \(L\),
  and the total mass formula VII.7.12(14). The kernel count in that
  formula uses the inverse image in \(\Omega\), as in (7)–(8).
* `Realization` adds the local and global measure data to these
  hypotheses. The local point mass is \(1/|C_v|\). A base cylinder
  normalization and unit integral volumes away from that base determine
  the volume of \(L\). The quotient measure comparison on a fundamental
  domain of the countable kernel of \(g\) uses the restriction of the
  target measure to the image of \(g\), allowing a finite cokernel.

For finite nonempty \(\Omega\) and \(C_v\), and \(\tau_G\ne0\), the
last assertion is the conditional form of the lemma on p. 904,

\[
  \frac{[Q:N]}{|\Omega|}
    = \frac{\tau_I}{\tau_G}\,d\,\prod_{v\in V}|C_v|.
\]

In the application \(C_v\) is the group of local points of the
component quotient and \(d\) is the order of the cohomological
cokernel. The arithmetic realizations, including the total mass
identity, remain explicit inputs.
