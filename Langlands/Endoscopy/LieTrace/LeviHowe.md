# Howe finiteness by induction over the ambient Levi

`LeviHoweStatement` is the induction of Waldspurger, *Une formule des
traces locale pour les algèbres de Lie p-adiques* (1995), IV.1–6,
expressed as an implication from a support property and a conjugation
formula. The intended family is \(D_{j,i}=J_M^{G_j}(X_i,\cdot)\) for a
fixed Levi \(M\), ambient groups \(G_j\) containing it, and a set of
points conjugate under \(M\) into a common compact subset of its Lie
algebra. The statement also works for other distributions with the
same properties.

* `OrbitNeighborhoodSupport` requires a compact set of orbit
  representatives, allowing repetitions and unused points, and the
  vanishing in III.3(a). For every neighborhood \(U\) of \(X_{j,i}\),
  a test zero on the saturation of \(U\) is killed by \(D_{j,i}\).
  A locally constant test vanishes on the closure of its zero set.
* The conjugation hypothesis is the form of III.3(f) with the term
  for the ambient group separated off. For \(f'(g\cdot Z)=f(Z)\),
  it requires
  \[
    D_{j,i}(f')=A_i(f)+\sum_q D_{a(q),i}(T_{q,g} f).
  \]
  Here \(A_i(f)\) is independent of \(g\), the finite index \(q\)
  runs over proper terms, and \(d(a(q))<d(j)\). The dimension of the
  ambient group is a possible choice of \(d\). The finite index may
  be empty. `IsParabolicTransform` specifies the actual integral
  form of the maps \(T_{q,g}\) as in `ParabolicTest`, allowing the
  dependence on \(g\) in the locally constant weight.

The conclusion `HoweFinite` means that on tests of any fixed open
additive period the rows span a finite-dimensional space. Indeed,
subtracting the conjugation formula at the identity cancels the
ambient term. For each lower group the common period in `ParabolicTest`
allows one use of the inductive bound for all conjugating elements.
This provides the finite-dimensional error space in `WeightedDescent`.
The geometric support and conjugation formulas for particular orbital
integrals are inputs to this implication.
