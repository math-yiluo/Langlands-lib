# Reduction of Kottwitz's archimedean factor for the Harris signatures

The proposition `HarrisDiscreteSeriesWeylParametrizationStatement` asks for a
bijection between two types. The first is the subtype of actual
`IsPacketMember` representations quotiented by
`RealRepresentation.IsEquivalent`. The second is the type of right cosets
of the signature-preserving permutations in the full product of
permutation groups at the real places. The hypotheses on the signatures,
coefficient, Haar measure and central character are those of
`HarrisArchimedeanFactorStatement`. Both statements use the same coefficient
and Hilbert-space universes.

Kottwitz describes the discrete-series packet with the central and
infinitesimal characters of the contragredient coefficient on printed
p. 657 and uses the real and complex Weyl cosets on printed p. 659 of
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), §3. The classification behind the parametrization
is Harish-Chandra's description of discrete series by regular torus
parameters modulo the real Weyl group. In the connected semisimple setting
of his Theorems 15 and 16, the fiber at \(\lambda\) uses the Weyl translates
that belong to the relevant torus lattice. To obtain the stated input, one
must account for regularity and the lattice for the algebraic coefficient,
the center of the similitude group, and the comparison of the classified
discrete series with `IsPacketMember` in every carrier universe. The
parametrization is a hypothesis of the reduction.

For `harrisArchimedeanFactorReduction`, a complete pairwise inequivalent
list induces a bijection from `Fin m` to the packet classes. Pairwise
inequivalence gives injectivity by `Quotient.exact`, and exhaustivity gives
surjectivity by `Quotient.sound`. Composing with the assumed parametrization
and using `harrisWeylQuotientCard` gives \(m=n\).
The theorem `harrisKottwitzComponentCount` gives component count one, so
the product in `HarrisArchimedeanFactorStatement` is \(n\).

Kottwitz's source identifier is `kottwitz-1992-lambda-adic-simple-shimura`,
SHA-256 `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
[Original article](https://doi.org/10.1007/BF02100620)

Harish-Chandra, *Discrete series for semisimple Lie groups. II. Explicit
determination of the characters*, Acta Math. 116 (1966), Introduction,
printed pp. 2–3, and Theorems 15 and 16, printed pp. 94 and 96.
Source identifier `harish-chandra-1966-discrete-series-ii`, SHA-256
`3ad72529bddbfe96e537bc3f49df6aa3223169c2abbe265d858c32c48545f3d9`.
[Original article](https://doi.org/10.1007/BF02392813)
