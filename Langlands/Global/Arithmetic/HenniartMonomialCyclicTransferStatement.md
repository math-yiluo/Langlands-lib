# Cyclic transfer of monomial associations

`Langlands.Global.HenniartMonomialCyclicTransferStatement.{uW, uP}` is a
proposition for CM number fields `F`, `E` and `D` with compatible embeddings
into a common finite Galois extension `L/F`. The extension `E/F` is Galois of
prime degree, hence cyclic. The relative Weil groups use an arithmetic
fundamental class family `c` and its restriction law `h`. The proposition
uses the compactness instances for `AdeleQuotient F` and `AdeleQuotient E`.

The inputs are a Hecke character `ξ` of `D` that is relatively regular over
`F` and satisfies `ξ ∘ complexConj = ξ⁻¹`, and a cuspidal class `π` of
`GL_{r+1}(𝔸_F)` that is a weak automorphic induction of `ξ`. Relative
regularity requires distinct archimedean components above each archimedean
place of `F`, compared via the completion maps.

The proposition asserts the existence of families `πE` and `A` on the same
finite index set `Fin k` with the following properties.

- The multiset `Finset.univ.val.map πE` is a unitary isobaric weak base
  change of the singleton data of `π`. Each cuspidal class in the multiset
  has positive rank and is unitarizable. The attached unramified spectra
  have matching rank, and the upper eigenvalues at `w` are the
  residue-degree powers of the lower eigenvalues at `v` for all `w | v`
  outside a finite set of lower places.
- Each `A i` is an irreducible unitary complex representation of
  `W_{L/E}` weakly associated with `πE i`. The association includes
  continuity, equality of ranks and agreement of the Euler polynomials at
  almost all finite places with a spectral system attached to `πE i`.
- The direct sum `⨁ i, A i` is equivariantly linearly isomorphic to
  `Ind_{W_{L/D}}^{W_{L/F}} (ξ ∘ τ_D)` restricted along the actual
  intermediate-field inclusion `W_{L/E} → W_{L/F}`. Here `τ_D` is the
  geometrically normalized reciprocity map on the relative Weil group
  used by `inducedReciprocityRepresentation`.

The multiset and the direct sum count every index, including repetitions.
The Weil carrier universe `uW` and the automorphic spectral presentation
carrier universe `uP` are independent. The number fields lie in `Type`.

## Provenance

Henniart attaches the cuspidal weak induction of a Hecke character to its
monomial Weil representation. In the proof of Proposition 4.8, Harris
restricts the monomial induction at each step of his tower and attaches a
cuspidal representation to each Mackey summand before taking their isobaric
sum. Arthur–Clozel describe the weak cyclic transfer of a unitary cusp as a
cuspidal lift or an isobaric sum of a cuspidal orbit. The proposition asks for
the constituentwise compatibility of those transfers for the supplied
monomial pair. The individual weak associations give the pairs for the
comparison of exact local Weil classes with supercuspidal supports.

- G. Henniart, *Une preuve simple des conjectures de Langlands pour GL(n)
  sur un corps p-adique* (2000), §2.2, pp. 443–444, and §3.4, p. 449.
  Registered source `henniart-2000-simple-proof`, SHA-256
  `be283c3e8187f1eed365537c72379c3e06e7791756954c2ac783c6beea2979de`.
  [Registered original](../../../notes/henniart/sources.md#h00)
- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field,
  n < p* (1998), Definition 1.3(b), p. 186, Definition 2.3, p. 193, and
  Proposition 4.8 and its proof, pp. 201–203. Registered source
  `harris-1998-local-langlands`, SHA-256
  `7934239ea37d0b91f741ae70c2ac157fe5d619cda4dd992ac24e39ae460c375b`.
  [Registered original](../../../notes/henniart/sources.md#ha98)
- J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
  Theory of the Trace Formula* (1989), Chapter III, Definition 1.1, p. 199,
  Definition 4.1 and Theorem 4.2(a)–(c), pp. 202–203, and Lemmas 6.3–6.4,
  pp. 217–218. Registered source `arthur-clozel-1989-base-change`, SHA-256
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
  [Cyclic transfer formulation](../../Automorphic/Unramified/IsobaricCyclicTransferStatement.md)
