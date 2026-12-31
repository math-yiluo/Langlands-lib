# Finite Taylor formulas on a real semisimple fibre

Fix a family \(O_j\) on a real \(K\)-space, a member \(S=O_j\), and a
collection \(W_a\) of one-sided weighted sums of strongly regular values
as in `KOrbitalTaylorPassage`. The parameter \(a\) ranges over an
arbitrary index type. `kTaylorSampling` requires compact approach with
controlled orbit limits and smooth scalar extensions on each quotient
test, separately for each \(a\). Write \(W_{a,t}(v)\) for the sum on the
regular data \(v\).

Assume the chart models are finite-dimensional, the components over \(S\)
have `OrbitRepresentatives`, and the local test quotient over `locus S`
admits `ArchOrbital.Coefficients`. The last condition is a closed linear
embedding into a product of copies of \(\mathbb C\). Its coordinates may
be unrelated to \(W\).

`KOrbitalTaylorDetectionStatement` gives the following equivalence.

* On a quotient test \(f\), suppose every \(W_{a,t}(p\mapsto I_p(f))\)
  is \(o(t^n)\) as \(t\to0^+\) for every natural \(n\). Then the
  localization of \(f\) at `locus S` is zero. This is `kTaylorDetection`.
* Each \(d\) in `geomOver C S` has a finitely supported family of scalars
  \(c_{a,n}\) such that for every quotient test \(f\) and every choice of
  smooth scalar extensions \(g_a\) of its sums,
  \[
    d(f)=\sum_{a,n}c_{a,n}\,g_a^{(n)}(0)/n!.
  \]
  The same \(c\) works for every pair \(v,F\) satisfying `kRepresents C O v F`.
  The sums on \(v\) have smooth extensions, and for any such extensions
  \(g_a\) and dual measure \(m\),
  \[
    F(\iota_j(d\otimes m))
       =m(\mathrm{vector}(C))\sum_{a,n} c_{a,n}\,g_a^{(n)}(0)/n!.
  \]

Under detection, two locally represented expressions agree on the
whole measured summand over \(S\) if the differences of their regular
sums are \(o(t^n)\) for every \(a,n\). Here \(\iota_j\) is `kGeomInclude`.

This is a criterion for the geometric comparison in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), V.1.11,
pp. 489–490, equations (1)–(4). It combines the weighted coefficient
calculation of `KOrbitalTaylorPassage` with the spanning principle in
`ChamberModel`. It does not construct a closed model, a detecting
collection of sums, or the two local representatives.
