# The compact picture of the normalized induced representation

Module `Langlands.Representation.RealReductive.InductionCompactPicture`, namespace
`Langlands.RealReductive.ParabolicPair`. Design note
`notes/representation/real-reductive-groups-design.md`, D6.2.

## Setting

`R : RealReductiveGroup 𝔸 G` is a linear real reductive group, `P : ParabolicPair R` a parabolic
pair, `M = P.zeroLeviSubgroup`, `σ` a Hilbert representation of `M` and `ν ∈ 𝔞*_ℂ`
(`P.ComplexDual`). The module `Induction` defines two closed subspaces of `L²(K, σ.Space)`, for
the normalized Haar measure of `K`:

- `normalizedInductionSpace P σ ν`, the closure of the restrictions to `K` of the smooth vectors
  of `Ind_{MAN}^G(σ ⊗ e^ν ⊗ 1)`; it is the space of `normalizedInduction P σ ν` (module
  `InducedRepresentation`);
- the compact picture `normalizedInductionCompact P σ`, of the `f` with `f(· m) = σ(m)⁻¹ f` for
  `m ∈ K ∩ M`, which does not involve `ν`;

and the isometric inclusion `normalizedInductionToCompact P σ ν` of the first into the second
(restriction to `K`). The module `InductionStatementProof` proves that the two subspaces are
equal (`normalizedInductionSpace_eq_compact`, the first part of its proof
`normalizedInductionStatement` of `NormalizedInductionStatement`); this module uses that
equality.

## Definitions

- `normalizedInductionCompactEquiv P σ ν` is **the compact picture**: the isometric linear
  equivalence `normalizedInductionSpace P σ ν ≃ₗᵢ[ℂ] normalizedInductionCompact P σ` given by
  the equality `normalizedInductionSpace_eq_compact` of the two closed subspaces
  (`LinearIsometryEquiv.ofEq`).

## Results

- `normalizedInductionSpace_eq`: `normalizedInductionSpace P σ ν = normalizedInductionSpace P σ
  ν'` for all `ν, ν'`. Both sides equal the compact picture by
  `normalizedInductionSpace_eq_compact`, and the compact picture does not depend on `ν`.
- `coe_normalizedInductionCompactEquiv`: on elements, the equivalence is the identity of
  `L²(K, σ.Space)`.
- `normalizedInductionCompactEquiv_toLinearIsometry`: as a linear isometry, the equivalence is
  the inclusion `normalizedInductionToCompact P σ ν`, that is, restriction to `K`.

## Sources

- Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*, Princeton
  University Press, 1986, Ch. VII, §1, printed p. 169 (PDF p. 183): the compact picture.
  Restriction to `K` identifies the induced space with the space of `f` on `K` with
  `f(km) = σ(m)⁻¹ f(k)` for `m ∈ K ∩ M`, and this space does not depend on `ν`. Knapp states
  this for a linear connected reductive group and an irreducible unitary `σ`. Here it is the
  first part of `NormalizedInductionStatement`, which is stated and proved for every linear real
  reductive group and every Hilbert representation `σ` of `M`.
