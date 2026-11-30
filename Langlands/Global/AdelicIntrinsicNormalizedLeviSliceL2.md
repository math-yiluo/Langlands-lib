# Square-integrable slices on the intrinsic Levi

## Statement

Let `fam` be a standard parabolic family of `G` and `I ≤ J` standard indices. The
Levi `M = M_J` carries the intrinsic standard family `fam.intrinsicStandardFamily J`
and `I` defines its standard index `fam.intrinsicStandardIndex J I h`; write `P'`
for the corresponding standard parabolic of `M`. Let `K` be a subgroup of `G(𝔸)`
and `K_M` its preimage in `M(𝔸)`, `rho` a matrix representation of `G`, and
`hsG` the smoothness of `G` of some relative dimension `d`.
`IntrinsicNormalizedLeviSliceL2Statement` has the following hypotheses.

- `K` is a maximal compact subgroup of `G(𝔸)` and `K_M` is a maximal compact
  subgroup of `M(𝔸)`.
- `K` is Iwasawa compact (`IsIwasawaCompact`) for the minimal parabolic, and its
  trace on every standard Levi is maximal compact there.
- `rho` is a closed embedding.
- `ψ` is a square-integrable inducing form on the parabolic of `I` for `K`
  (`IsSquareIntegrableInducedForm`).

The conclusion: for every `k ∈ K`, the normalized Levi slice
`m ↦ normalizedLeviValue ψ m k`, that is \(m \mapsto \delta_{P_J}^{-1/2}(m)\,\psi(mk)\)
on `M(𝔸)`, is a square-integrable inducing form on `P'` for `K_M`, the restriction
of `rho` to `M` and the smooth structure `fam.leviSmooth J` of `M`.

## Proof

`intrinsicNormalizedLeviSliceL2` applies `normalizedNestedLeviL2` to the intrinsic
presentation of the nested Levi parabolic data (`standardNestedLeviParabolic`,
`intrinsicPresentation`). The two hypotheses of that theorem which are data are
supplied as follows. The isomorphism between the Levi of `P'` and the Levi of the
parabolic of `I`, compatible with the embeddings into `G`, is
`exists_intrinsicPresentation_leviIso`. The half-modulus product identity is
`nestedParabolicHalfModulus`, restricted from `P'` to its Levi: the homomorphism
`P' ⟶ P_I` of that theorem, composed with the Levi embedding of `P'`, equals the
Levi isomorphism followed by the Levi embedding of `P_I`, because both have the
same composite into `G` and `P_I ⟶ G` is a monomorphism.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023) 109107,
§4.1, p. 16: (4.1) characterizes the relative Eisenstein series of `φ ∈ A²_P(G)`
by Eisenstein series of the Levi `M_Q` with inducing forms `φ_{M_Q, k}`, to which
the theory of Eisenstein series of square-integrable forms is then applied. That
`φ_{M_Q, k}` is square integrable for `P ∩ M_Q` is used there without statement;
this file proves it for the Library's intrinsic standard family of the Levi.
