# Sections of an injective complex with homology in degrees zero and one

Let \(C\) be an abelian category with enough injectives and a derived
category, \(D\) an abelian category with a derived category, and
\(\Gamma : C \to D\) an additive functor. Let \(K\) be a cochain complex in
\(C\) indexed by \(\mathbf N\) with injective terms (`hinj`) and exact in
every degree \(i+2\) (`hex`), so that its cohomology is concentrated in
degrees \(0\) and \(1\). Write \(Z^1\) for its first cycles and \(B^1\) for
the image of \(K^0 \to Z^1\).

- `firstBoundarySequence K` is \(0 \to Z^0 \to K^0 \to B^1 \to 0\) and
  `firstBoundarySequence_shortExact` proves it short exact.
- `firstHomologySequence K` is \(0 \to B^1 \to Z^1 \to H^1(K) \to 0\) and
  `firstHomologySequence_shortExact` proves it short exact.
- `firstCyclesResolution K hinj hex` is the injective resolution of
  \(Z^1\) given by the terms \(K^1 \to K^2 \to \cdots\) (the restriction of
  \(K\) along \(i \mapsto i+1\)).
- `derivedFirstCyclesIso K Γ hinj hex n` is the resulting isomorphism
  \(R^{n+1}\Gamma(Z^1) \cong H^{n+2}(\Gamma K)\).
- `edgeSequence K Γ hinj hex n` is the sequence
  \[
    R^{n+2}\Gamma(H^0(K)) \to H^{n+2}(\Gamma K) \to R^{n+1}\Gamma(H^1(K)).
  \]
  Its first map is the image of \(B^1 \to Z^1\) under \(R^{n+1}\Gamma\),
  transported along \(R^{n+1}\Gamma(B^1) \cong R^{n+2}\Gamma(H^0(K))\) and
  `derivedFirstCyclesIso`. The isomorphism is the connecting morphism of
  `firstBoundarySequence`, invertible because
  \(R^{j}\Gamma(K^0) = 0\) for \(j \ge 1\) as \(K^0\) is injective, composed
  with \(Z^0 \cong H^0(K)\). Its second map is \(R^{n+1}\Gamma\) of
  \(Z^1 \to H^1(K)\) after `derivedFirstCyclesIso`.
- `edgeSequence_exact` proves exactness in the middle, from the long exact
  sequence of \(R^{\bullet}\Gamma\) for `firstHomologySequence`.
- `edgeSequenceMap K Γ hinj hex τ n` is the morphism of edge sequences
  induced by a natural transformation \(\tau : \Gamma \to \Delta\) of additive
  functors: \(R^{n+2}\tau\), the map on \(H^{n+2}\) of \(\tau\) applied termwise
  to \(K\), and \(R^{n+1}\tau\). `edgeSequenceMap_id` and
  `edgeSequenceMap_comp` give functoriality in \(\tau\).

The commutativity of `edgeSequenceMap` uses that the shift isomorphism for
the restricted resolution commutes with the termwise map, and that the
connecting morphism of `firstBoundarySequence` is natural in the functor
(`DerivedPlus.rightDerivedδ_commutes`).

When \(K\) is an injective resolution of a sheaf on the source pushed
forward along a map, this is the exact sequence of terms of total degree
\(n+2\) in a Leray spectral sequence with only two nonzero rows, the
calculation used in the induction proving SGA 4, Exposé XI, Lemme 4.5
(`sga4-1973-tome3-deligne-xvii-original-scan`, printed pp. 75–77, PDF
pp. 78–80). The Lean statement is the purely homological version for an
arbitrary additive functor.
