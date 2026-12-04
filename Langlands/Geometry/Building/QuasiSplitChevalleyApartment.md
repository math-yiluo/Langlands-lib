# The unadjusted Chevalley point of a quasi-split apartment

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Construction 6.1.21, printed pp. 207–208 (PDF pp. 238–239), relates the
Chevalley valuation of a \(k\)-pinning to the Galois-fixed Chevalley
valuation of the corresponding split pinning. Proposition 6.1.19
establishes the valuation axioms and valuation compatibility over \(k\).

Let \(v\) be a surjective integer valuation of a field \(k\) with Henselian
valuation ring. The `IntegerValuationBuildingData` supply a connected
reductive group \(G\), a maximal split torus \(S\), and its compatible
apartment. A `GaloisCompatiblePinningData` over a finite Galois extension
\(K/k\) supplies a split pinning over \(K\) on the base change of a
torus \(T\). The inclusion of \(T\) over \(k\) is a closed representative
of the full centralizer of \(S\).

`henselianSplitChevalleyOrigin` uses the chosen Chevalley model of the
split pinning, with the unique extension of \(v\) as a real additive
valuation in the normalization of \(k\). The values on units give its
real order. The extension takes at least three values because \(v\) is
surjective. Invariance of this extension under coefficient
automorphisms gives `galoisAction_henselianSplitChevalleyOrigin`.

`IntegerValuationBuildingData.chevalleyRootFunctionFamily` takes the
torus-then-field restriction of this valuation. The torus map is the
base change of the canonical factorization \(S\to T\to G\) through
the whole centralizer. The restriction evaluates the scaled root
filtrations on the extended rational points.
`torusFieldRestrictedApartmentOfGaloisFixed` places this very family in
an integer-valued apartment with full centralizer compatibility. The
opposite-pair condition for multipliable roots is supplied by
`quasiSplitMultipliableOpposite`. Compatibility is invariant under
change of representative of the centralizer, and uniqueness of the
compatible apartment class identifies the constructed class with the
supplied class for \(S\). Thus `chevalleyPoint` is an actual point of
that apartment, with the unadjusted restricted family as its value.

`chevalleyPointOfCentralizer` starts with a specified torus representing
the centralizer and a finite Galois splitting field of that torus.
It uses `TorusCentralizerTorusData.galoisCompatiblePinningData` to obtain
the pinning while retaining exactly this torus and its inclusion.

The apartment uses the reduced translation space modulo the common root
kernel, which is the adjoint convention of corrected §6.1(c)
(*Corrections and additions*, 1 November 2024, p. 32). The choice of
origin precedes the trace-one translation of Construction 6.1.18.
