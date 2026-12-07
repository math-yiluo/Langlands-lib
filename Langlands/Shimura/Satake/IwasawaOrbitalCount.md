# Counting Satake and orbital supports

`iwasawaOrbitalCount` proves `IwasawaOrbitalCountStatement`. The argument
is a discrete-quotient form of the comparison of ordinary and orbital
integrals in Cartier, *Representations of \(p\)-adic groups: a survey*,
§4.1, Lemma 4.1, and §4.2, Theorem 4.1, proof step (B). Here the
integrals are replaced by counts of supports in \(G/K\).

The inclusion of \(U\) in \(G\) induces an injection of left-coset
spaces \(U/(U\cap K)\to G/K\). The hypothesis that a coset has valuation
zero exactly when it is represented by an element of \(U\) is used in
both directions. Its forward direction shows that the orbital support
\(O\), which lies in the valuation-zero slice, is in the image of the
injection. Its reverse direction gives \(\nu(u)=0\) for every
\(u\in U\). Since \(t\in B\), the valuation is additive under left
multiplication by \(t\) (`IwasawaValuation.coset_smul` and
`IwasawaValuation.map_mem_mul`). Hence left translation by \(t\)
identifies the same quotient with the valuation-\(\nu(t)\) slice, and
the Satake support \(S\) at \(\nu(t)\) lies in the image of the
translated injection.

Pull back \(S\) along the translated injection to \(S'\) and \(O\)
along the original injection to \(O'\). The set \(S'\) is finite because
a level Hecke function is finitely supported
(`IwasawaValuation.satakeSupport_finite`) and the translated injection
is injective. The saturation condition required by
`compactOpenQuotientCount` is that \(e\) pulls back the preimage of
\(S'\) in \(U\) exactly to the preimage of \(O'\). It follows for each
\(u\in U\) from the Lang hypothesis \(t\,e(u)=u^{-1}tu\), additivity of
\(\nu\) at \(t\in B\), and \(\nu(u)=\nu(e(u))=0\): both membership
conditions become the nonvanishing of the Hecke function at the coset
of \(u^{-1}tu\).

`compactOpenQuotientCount` is applied to the subgroup \(U\cap K\) of
\(U\). It uses the hypotheses that \(U\cap K\) is open and compact in
\(U\), that \(\mu\) is a Haar measure, and the scaling identity
\(e_*\mu=c\,\mu\). It returns finiteness of \(O'\) and
\(|O'|=c\,|S'|\). The image of \(O'\) is \(O\), so \(O\) is finite.
Injectivity of both maps, with \(O\) and \(S\) in their images, gives
\(|O'|=|O|\) and \(|S'|=|S|\), which is the stated count.

`IwasawaValuation.satakeSupport_doubleCosetElement_ncard` identifies the
Satake support count of a double coset indicator with its Satake
coefficient via `IwasawaValuation.satake_doubleCosetElement_coeff`.
