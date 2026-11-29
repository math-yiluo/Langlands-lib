# Integral lattice encoding of an isobaric local support

The module `Langlands.Automorphic.IsobaricSupportLattice` contains two
definitions in the namespace `Langlands.Automorphic.IsobaricData`, both for a
prime `p` and a p-adic field `K : PadicField.{uK} p` with its canonical
topology. It states and proves no theorem.

## Support labels and cuspidal data

The relation `IsobaricData.HasLocalSupercuspidalSupport` attaches to isobaric
data a multiset of *successor-rank labels*
`⟨r, π⟩ : Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K r.succPNat`, where
`π` is a genuine supercuspidal isomorphism class of `GL_{r+1}(K)` (the
Jacquet-vanishing class space `PadicField.SupercuspidalClass` at rank `r + 1`).
The same classes also appear as positive-rank cuspidal data
`K.canonicalTopologicalData.CuspidalDatum.{uV, uK}`: a rank `n` with a proof
of `0 < n` and a supercuspidal isomorphism class of `GL_n(K)`.

`supportDatumEquiv K` is an equivalence between these two types. Its forward
map is the published `Correspondence.supercuspidalSupportDatum K`, which sends
`⟨r, π⟩` to the datum of rank `r + 1` with the same class `π`. Its inverse
rules out rank `0` by the positivity proof and sends a datum of rank `n + 1`
with class `c` to `⟨n, c⟩`. Both round trips hold by definition. In
particular `supercuspidalSupportDatum K` is injective, so relabeling a support
multiset loses no occurrence.

## The lattice element of a support

`PadicSupercuspidal.Lattice.{uK, uV} K` is the free integral module, with
finite support, on the basis `PadicSupercuspidal.Basis K` of pairs of a
positive rank `n` and a supercuspidal class of `GL_n(K)`.

`localSupportLattice K` is the additive map from multisets of
successor-rank labels to this lattice obtained by composing
`Multiset.map (supercuspidalSupportDatum K)` with the published
`PadicField.TopologicalData.supportLattice` of the canonical topology. That
map sends a multiset of cuspidal data to the sum of the generators
`generator (cuspidalDatumBasisEquiv d)` over all its occurrences. Hence
`localSupportLattice K s` is the sum, over all occurrences `⟨r, π⟩` of `s`
counted with multiplicity, of the generator of the basis element
`⟨r + 1, π⟩`. By `PadicField.TopologicalData.supportLattice_apply` and the
injectivity of the relabeling, the coefficient of that basis element is the
multiplicity of `⟨r, π⟩` in `s`; this file does not state that consequence
as a lemma.

## Provenance

These are internal encodings, not definitions from a source. The support
multisets they encode are the supercuspidal supports of Zelevinsky,
*Induced representations of reductive p-adic groups II* (1980),
Proposition 1.10, as used in `IsobaricData.HasLocalSupercuspidalSupport`.
The target lattice is the one on which
`Henniart.Numerical.cyclicBaseChangeLatticeMap` acts, so that a comparison
of local supports under a cyclic base change map can be stated as an
equality of lattice elements, as in
`IsobaricData.CyclicBaseChangeLocalSupportComparisonStatement`.
