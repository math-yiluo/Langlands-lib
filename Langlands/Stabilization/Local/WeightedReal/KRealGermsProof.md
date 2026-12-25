# Descent of the measured geometric pairing to regular germs

The theorem `kRealGerms` proves `KRealGermsStatement` of the module
`Langlands.Stabilization.Local.WeightedReal.KRealGerms`: for every real
`MW.KSpace` \(K\), every choice `C` of analytic component data and every set
\(O\) of points, the measured geometric pairing `kLocalPairing C O` depends
only on the regular germ of the test over \(O\), and it factors uniquely
through `kOrbitalGerms C O` with the pure tensor formula
\(T([f\otimes n])(\delta\otimes m)=m(n)\,\delta(f)\). This is the
dependence on regular orbital values near a semisimple class used for local
representatives in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1 (2016), V.1.3, p. 475, and in the comparison of
V.1.11, pp. 489–490.

The analytic input is the smooth invariant cutoff property
`ArchIntegrals.invariant_cutoffs` in each component. The rest is the finite
component decomposition of geometric distributions and linear algebra.

## One component

The private lemma `component_vanish` takes a measured test
\(f\in I(C)\otimes\mathrm{Mes}(C)\) whose regular values
`kRegularValues C f` lie in `kRegularNull C O`, a distribution
\(d\in\) `geomOver C O` and a component index \(i\). Let \(u\) be the
\(i\)-th component, under `KOrbital.equiv`, of the Haar coordinate
`testCoord C (I C) f`, and let \(A\) be the component orbital space
`(C i).orbital`. The lemma shows that the \(i\)-th component of \(d\)
(`KOrbital.split`) vanishes at \(u\).

The null condition gives, in component \(i\), a smooth function
\(q\ge 0\) that is constant on strongly regular rational orbits, zero over
`overSemisimple (K.θ i) (part O i)`, and such that every regular point \(p\)
with \(q(p)<1\) has value zero.

1. `ArchIntegrals.invariant_cutoffs`, applied to \(q\) and the closed set
   \(\{0\}\), gives `A.Cutoffs` for \(q^{-1}(0)\) along the filter
   `ArchIntegrals.near (fun p => q p.val) {0}` of regular indices.
2. By `ArchOrbital.Cutoffs.map_away`, the image in the orbital quotient of
   the tests whose topological support misses \(q^{-1}(0)\) (`A.away`) is
   the space of classes whose regular orbital values vanish eventually
   along that filter. The interval \((-\infty,1)\) is a neighborhood of
   \(0\), and `KOrbital.eval` identifies the regular values of \(u\) at
   \(p\) with the values of the full test at \(\langle i,p\rangle\), which
   vanish when \(q(p)<1\). So \(u\) is the class of a test \(v\) in
   `A.away (q ⁻¹' {0})`.
3. The \(i\)-th component of \(d\) lies in `A.supported` of
   `overSemisimple (K.θ i) (part O i)`, by the defining property of
   `KOrbital.split`. Since \(q\) vanishes on this set, `A.supported_mono`
   puts it in `A.supported (q ⁻¹' {0})`, so it kills the class of \(v\),
   which is \(u\).

## The whole pairing

The private lemma `pairing_vanish` shows that `kLocalPairing C O d f = 0`
for every \(d\in\) `geomOver C O ⊗ DualMes C` when the regular values of
\(f\) are null. By definition of `KOrbital.pairing`, the pairing is the value
of the distribution coordinate `distCoord C _ d` at the test coordinate
`testCoord C _ f`. The component set is finite, and `KOrbital.sum_split`
writes this value as the sum over components of the values of the
components of the distribution at the components of the test. Every summand
vanishes by `component_vanish`.

## Independence and factorization

Independence of the representative is `pairing_vanish` applied to
\(f-g\), using linearity of `kRegularValues C` and of the pairing.

Let \(P\) be `(kRegularGerm C O).rangeRestrict`, which is surjective onto
`kOrbitalGerms C O`, and let \(B\) be the flip of `kLocalPairing C O`, a
linear map from measured tests to the dual of
`geomOver C O ⊗ DualMes C`. If \(P(f)=0\), then the class of
`kRegularValues C f` in the quotient by `kRegularNull C O` is zero, so
`pairing_vanish` gives \(B(f)=0\). Hence \(\ker P\le\ker B\), and
`LinearMap.liftOfSurjective` produces \(T\) with \(T\circ P=B\), which is
the first property of the statement. On a pure tensor \(f\otimes n\) and
\(\delta\otimes m\), `KOrbital.pairing_tmul` evaluates the pairing as
\(m(n)\) times the value at \(\delta\) and \(f\) of the pairing map
`(KOrbital.invariant C).pairMap (geomOver C O)`, which is
\(\delta(f)\) by definition; this is the formula. A second linear map with the first property agrees with
\(T\) on the image of \(P\), which is everything by surjectivity, so \(T\)
is unique.
