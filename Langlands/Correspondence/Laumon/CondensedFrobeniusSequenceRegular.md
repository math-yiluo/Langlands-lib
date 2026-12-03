# The Frobenius sequence for the regular module

`Langlands.Henniart.Laumon.CondensedFrobeniusSequenceRegularStatement` quantifies over
a finite field \(k\), a prime \(\ell \ne \operatorname{char} k\), and a morphism
\(t \colon U \to \operatorname{Spec} k\) from a scheme \(U\).
With \(\Lambda = \texttt{Profinite.padicAlgClRingObj}\ \ell\) and
\(p \colon \bar U \to U\) the geometric-fibre projection, it asserts the Frobenius
property of the regular \(\Lambda_U\)-module
`Mod.regular (condensedRingObj Λ U)` on the pro-étale site of \(U\). Thus the unit
identifies that module with the invariants of \(p_*p^*\Lambda_U\),
\(\psi_{\Lambda_U}-1\) is epic, and \(p^*\Lambda_U\) is \(p_*\)-acyclic.
Here \(\psi_{\Lambda_U}\) uses the geometric-fibre Frobenius structure
`geometricFiberProjLowerStarFrobeniusIso Λ t` via `IsoAlgebra.frobeniusSequence`.

The three conditions are obtained from
[CondensedGeometricFiberFrobeniusSequence](CondensedGeometricFiberFrobeniusSequence.md)
by taking the module to be the coefficient ring. The statement allows an arbitrary
scheme \(U\) over \(k\), since a pro-étale cover trivializing a locally free module
may have members outside the finite-type setting. The implication from this
regular-module statement to the locally finitely presented input is proved in
[CondensedFrobeniusSequenceLocallyFinitelyPresentedOfRegular](CondensedFrobeniusSequenceLocallyFinitelyPresentedOfRegular.md).
