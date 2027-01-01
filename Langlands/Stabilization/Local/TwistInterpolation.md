# Prescribing induced traces away from the exceptional classes

`TwistInterpolation.Statement` is an interpolation lemma for the p-adic
argument in Mœglin–Waldspurger II, X.3.4, pp. 1162–1163, corollary (ii).
On p. 1163 the integration in (1) is over the ambient imaginary twists,
whereas the expansion of an orbital integral uses the full imaginary
twists of the inducing Levi. The lemma gives a sufficient condition for
keeping the first set of trace values while imposing exceptional
vanishing. It is conditional on the trace and expansion hypotheses below.

Fix a nonarchimedean local field of characteristic zero, a source space
\(\tilde G\), a local triplet \(t\), a map \(q\) from the rational points
to a topological space \(Z\), and additive height coordinates in a
subgroup \(\Lambda\) of a real vector space. Use a
`WeightedPadic.TraceOrbits` system \(D\) in those coordinates, including
its Paley–Wiener image property. For an actual compact locally constant
test \(f\) write
\[
 T_j f(\nu)=(D_j.\mathrm{induce}(\nu))(f).
\]
This uses the virtual normalized induction and origin phase in
`WeightedPadic.OrbitSource` with the source Haar measure. Choose a finite
set \(I\) of families induced from proper Levi spaces. For each \(i\in I\)
take Haar probability \(\sigma_i\) on its full twist torus, and a finite
list of translates \(s_{ij}+D_i.\mathrm{pull}(s)\) with the nonzero
vertical heights of `TorusSeparation.Translates`. Let \(\chi_{ij}\) be
the corresponding translated characters. Support in \(I\) means
\(T_j f=0\) for all \(j\notin I\).

In addition to `TorusSeparation.Statement` the hypotheses are as follows.

* Each \(T_i f\) for \(i\in I\) belongs to the complex span of lattice
  phases.
* For each test \(f\) there is a compact open level \(H\) with the
  following property. Let \(b_i(\nu)\) have equal values whenever the
  finite lists of values of the \(\chi_{ij}(\nu)\) agree up to a bijection,
  even across families in \(I\). Assign \(b_i(\nu)T_i f(\nu)\) to the
  selected trace vectors and zero elsewhere. Every finite linear
  combination of all the trace vectors lying in `withoutFixed e H` gives
  zero in the same combination of assigned values. This is an algebraic
  compatibility assumption, uniform in the multipliers.
* Every linear form \(\delta\) on the invariant quotient annihilating
  `Twisted.tests t q` admits densities \(c_i\in L^1(\sigma_i)\) such
  that for all tests \(h\) supported in \(I\),
  \[
  \delta([h])=\sum_{i\in I}\int T_i h(\nu)c_i(\nu)\,d\sigma_i(\nu).
  \]
  This is the form of the orbital expansion needed here, motivated by
  the appeal to [62], §5 on p. 1163. The annihilator formulation includes
  the passage from exceptional germs to these expansions. The lemma
  does not establish that passage or identify the densities.

Then every test \(f\) has a replacement \(h\) supported in \(I\), with
\([h]\in\)`Twisted.tests t q` and
\[
 T_i h(s_{ij}+D_i.\mathrm{pull}(s)) =
 T_i f(s_{ij}+D_i.\mathrm{pull}(s))
\]
for every selected family, every listed translate and every ambient
twist \(s\). Exceptional vanishing here means vanishing of the regular
orbital integrals near each label in `Twisted.exceptional t q`. This
set is empty outside the special triplets. The interpolation assertion
does not require a separation property of \(q\).
