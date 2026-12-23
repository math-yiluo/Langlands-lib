# The Langlands–Shelstad data in the finite setting of the χ-data comparison

Module `Langlands.Endoscopy.Cover.QuasiSplitComparison`. It states the passage from the quasi-split
data of Langlands–Shelstad to the data of the χ-data comparison of
`Langlands.Endoscopy.Cover.ChiDataComparison` on a finite Galois splitting field, and how the
output of that comparison is read back. This file states `QuasiSplitCoverComparisonStatement`,
`ChiComparisonWitnessStatement` and `DeltaIIITwoJointStatement` and proves none of them.

## The two settings

The quasi-split data of Langlands–Shelstad, *On the definition of transfer factors* (Math.
Ann. 278, 1987), §§2.5–2.6 and §3.5, are formalized in `Langlands.Endoscopy.TransferFactor.Relative`
(`QuasiSplitChoice`, `IsQuasiSplitChoice`):

- `F` carries `[ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]`, in any
  characteristic; `K` is a separable closure of `F`, without topology;
- the Weil group `W` acts through a homomorphism `q : W → Gal(K/F)`;
- the χ-data are given twice: `c.chi α : K^× → ℂ^×`, with no continuity condition, and
  `c.weilChi α : W → ℂ^×`, related on the stabilizer `W_{+α}` of a root `α` by
  `c.weilChi α w = c.chi α (art(W_{+α}) w)` (the field `chi_weilChi` of `IsQuasiSplitChoice`),
  where `art : Subgroup W → W → K^×` is an input with no further property;
- the root data, their bases and the dual torus embedding `c.dualTorus : T̂_K → GL_n(ℂ)` live on
  the lattices of `T_K`, the same lattices for `G` (`c.rootDatum`) and for `H` (`c.rootDatumH`,
  the roots of `T_H` carried to `T` by the admissible embedding).

The comparison `ChiComparisonLaw` (Kaletha, *On L-embeddings and double covers of tori over local
fields*, Amer. J. Math. 148 (2026), Definition 3.2.1, Definition 3.4.5 and the canonical map
(4.1.1), compared with LS §2.6) is a predicate on data over a field `E` with
`[TopologicalSpace F] [TopologicalSpace E]`:

- `W` acts through a continuous `q_E : W → Gal(E/F)`;
- the χ-data are `χ α : E^× → ℂ^×`, required to be χ-data (`IsChiDatum`) and continuous on the
  fields of definition (`IsContinuousChiDatum`); the χ-data on `W` of its embeddings
  `classicalMap χ` are `weilChi q_E art_E χ`, that is `w ↦ χ α (art_E(W_{+α}) w)`, with
  `art_E : Subgroup W → W → E^×`;
- the root datum, its base and `j : T̂_E → GL_n(ℂ)` live on the lattices of `T_E`.

## The comparison statement

`QuasiSplitCoverComparisonStatement`. Let `c` be an admissible choice (`IsQuasiSplitChoice`),
let `q` have dense range for the Krull topology on `Gal(K/F)`, and let `E ⊆ K` (an `IntermediateField F K`) a finite Galois extension of `F` splitting the torus `T` of
`c`, with any topology on `E`. Take over `E`:

- the Weil action: any continuous `q_E : W → Gal(E/F)` whose underlying homomorphism is
  `finiteWeilMap F E K q`, the restriction of `q` to `E`;
- reciprocity: any `art_E` that is an `E`-valued form of `art` on the stabilizers of the roots
  of `G` (`IsArtinRestriction`: `art_E(W_{+α}) w` maps to `art(W_{+α}) w` in `K`);
- the χ-data on `W`: `weilChi q_E art_E χ_E`, where `χ_E = chiRestriction F E K T c.chi`,
  `χ_E(α, x) = c.chi(α_K, x)` for `x ∈ E^×`;
- the lattices and root data: isomorphisms `eX : X^*(T_E) ≅ X^*(T_K)`, with `eX` the extension
  of scalars `characterExtension`, and `eY : X_*(T_E) ≅ X_*(T_K)`, and root pairings `P`, `P_H`
  over `E`, indexed like `c.rootDatum`, `c.rootDatumH` and identified with them by `eX`, `eY`
  (`IsPairingTransport`, with `W` acting through `finiteWeilMap F E K q` over `E` and through `q`
  over `K`), with bases `b`, `b_H` of the same supports as `c.base`, `c.baseH`;
- the dual torus embedding `j_E = c.dualTorus ∘ dualTransport eY`,
  `j_E(t) = c.dualTorus(t ∘ eY⁻¹)`, common to `G` and `H`;
- the pairing with `T(F)` for `Δ_III₂`: `a ↦ pair c.torus (dualTransport eY ∘ a)`;
- the L-groups `ᴸG = L.group` and `𝓗 = D.group`, the simple root homomorphisms `c.rootHom`,
  `c.rootHomH` and the sections `s₀`, `s_H`, unchanged.

Then:

1. on the `G` side, a matrix part `c_G : W → GL_n(ℂ)` is the matrix part of a χ-data embedding
   (`IsChiEmbedding`) for the data of `c` over `K` exactly when it is one for the data over `E`;
   the latter is `classicalMap` of `ChiComparisonLaw` for `χ_E`, `P`, `b`, `q_E`, `art_E`,
   `j_E`, `c.rootHom` and `s₀`;
2. the same on the `H` side, with `𝓗`, `P_H`, `b_H`, `c.rootHomH`, `s_H` and the same `q_E`,
   χ-data and `j_E`;
3. a function `a : W → T̂_E` is a cocycle of LS §3.5 (`IsDeltaIIITwoCocycle`) for the data over
   `E` exactly when `dualTransport eY ∘ a` is one for the data of `c`;
4. a value `v` is a value of `Δ_III₂` (`IsDeltaIIITwoValue`) for the data of `c` exactly when it
   is one for the data over `E`.

The matrix parts are not changed, so the output of `ChiComparisonLaw` over `E` concerns the
Langlands–Shelstad witnesses themselves, and a conjugating element `h ∈ T̂_E` gives
`j_E(h) = c.dualTorus(h ∘ eY⁻¹)` with `h ∘ eY⁻¹ ∈ T̂_K`. Since 1–4 hold for every such `E`, the
data over two such fields `E ⊆ E'` have the same witnesses, the same cocycles up to
`dualTransport` and the same values of `Δ_III₂`.

Data satisfying the hypotheses exist: `QuasiSplitChoiceDescentStatement` of
`Langlands.Endoscopy.Cover.FiniteDescent` gives `eX`, `eY`, `P`, `b`, `P_H`, `b_H` as required,
and `FiniteWeilMapStatement` gives the continuity of `finiteWeilMap F E K q` when `q` is
continuous. `CommonSplittingFieldStatement` gives a finite Galois `E ⊆ K` splitting `T`.

Provenance. The content is the comparison of the two formalized settings above. The χ-data
embeddings of LS §2.6 use the χ-data on `W` only at the roots `α` and on the stabilizers
`W_{+α}`; there the χ-data of the comparison equal those of `c`, because the stabilizer of `α`
for `q_E` is that of `α_K` for `q`, `art_E` agrees with `art` there and `chi_weilChi` holds.
The remaining changes are those of `ChiEmbeddingTransportStatement` and
`DeltaIIITwoCocycleTransportStatement` of `Langlands.Endoscopy.Cover.FiniteDescent`
(lattices and Galois group), together with the corresponding transport of `IsGaloisRootPairing`,
`IsRootSubpairing` and `IsTorusPairing` in `IsDeltaIIITwoValue`. The condition
`IsGaloisRootPairing` quantifies over the whole Galois group, while `IsPairingTransport` relates
the two settings only along the image of `W`; density of `q` makes `finiteWeilMap F E K q` onto
`Gal(E/F)` (`FiniteWeilMapStatement`), and the action of `Gal(K/F)` on the lattices of `T_K`
factors through `Gal(E/F)` since `T` splits over `E`.
Surjectivity of `q` onto `Gal(K/F)`, which fails for the Weil group (Tate, *Number theoretic
background*, Corvallis 1979, (1.4.1)–(1.4.2)), is not assumed; neither is any property of the
topology of `E` or any characteristic assumption.

## Reading the output of the comparison

`ChiComparisonWitnessStatement`. Let `ChiComparisonLaw` hold for data over `E`, let `χ` be good
(χ-data, continuous on the fields of definition) for the roots, and let `Witness` be any family
of matrix parts `c : W → GL_n(ℂ)` that are exactly those of the embeddings `classicalMap χ` (in
the use above, the Langlands–Shelstad witnesses, by part 1 or 2). Then there is a genuine
character `θ` with the χ-data normalization of `χ` (`HasChiCharacter`) such that

- every witness is the matrix part on the Weil section (`HasWeilMatrix`) of a twist of the
  canonical embedding by `θ` (`IsChiTwist`);
- the matrix part of every such twist is a witness;
- any two witnesses `c`, `c'` satisfy `c'(w) = j(h) c(w) j(h)⁻¹` for all `w`, for one
  `h ∈ T̂_E`.

These are the existence of `θ` and three of the conditions `ChiComparisonLaw` asserts for it
(twists have `classicalMap` matrix parts, `classicalMap` matrix parts come from twists, any two
twists are conjugate under `j(T̂_E)`), read through the equivalence with `classicalMap χ`; the last
item evaluates the conjugacy of the two twists at the points `(1, w)` of the Weil form.

## The comparison on the inputs of `Δ_III₂`

`DeltaIIITwoJointStatement`. Let `a : W → T̂_E` be a cocycle of LS §3.5 for data over `E` in the
form of the comparison: χ-data on `W` equal to `weilChi q art χ` with a continuous
`q : W → Gal(E/F)`, and `ᴸG` and `𝓗` with the same dual torus embedding `j` on the same lattices.
Suppose `ChiComparisonLaw` holds on the `G` side, for an inclusion `T → G`, and on the `H`
side, for an inclusion `T → H` and `𝓗` viewed as a matrix L-group
(`EndoscopicDatum.toMatrixLGroup`, which needs the points of `𝓗` over `1 ∈ W` to form a
connected set), with the same `q`, `art`, `χ` and `j`, and that `χ` is good for the roots of
both. Then the matrix parts `c_G`, `c_H` attached to `a` by `IsDeltaIIITwoCocycle`, with
`c_H(w) = j(a(w)) c_G(w)`, are the matrix parts on the Weil section of twists of the canonical
embeddings for `G` and for `H`.

## Hypotheses of the comparison not provided by the Langlands–Shelstad data

The output of `ChiComparisonLaw` needs `χ_E` to be good. By `QuasiSplitChoiceDescentStatement`,
`χ_E` is χ-data over `E`; its continuity on the fields of definition (`IsContinuousChiDatum`) is
not required by `IsQuasiSplitChoice`.

`ChiComparisonLaw` is asserted by `ChiDataComparisonStatement`, under hypotheses that
`IsQuasiSplitChoice` does not contain either: the reciprocity properties
`CoverDatum.IsArtinFamily` of `art_E` (values in the fields of definition, multiplicativity,
continuity, conjugation, transfer of squares), a pinned realization (`IsPinnedRealization`),
`IsSplitPairingOf` for the root pairing over `E` (given by `QuasiSplitChoiceDescentStatement` on
the `G` side), surjectivity of `q_E` (given by `FiniteWeilMapStatement` when `q` has dense
range) and `IsTopologicalGroup W`. On the `H` side it needs `T` as a maximal torus of `H`; the
data of `c` give the maximal torus `T_H → H` and the admissible embedding `T_H → T`.

## Where characteristic zero is used

No statement of this module assumes anything about the characteristic of `F`, and
`ChiComparisonLaw` is a predicate for arbitrary topological fields. Characteristic zero enters
only through `ChiDataComparisonStatement`, whose binders for the base field `F` and the finite
Galois extension `K` are `[NontriviallyNormedField F] [CharZero F] [LocallyCompactSpace F]
[NormedField K] [NormedAlgebra F K]`; to apply it here, with `E` in place of `K`, these normed
structures must induce the topologies of `F` and `E` used in `ChiComparisonLaw`. The
Langlands–Shelstad data of `Langlands.Endoscopy.TransferFactor.Relative` allow nonarchimedean
local fields of positive characteristic; for them `ChiDataComparisonStatement` gives nothing,
while `QuasiSplitCoverComparisonStatement` and the other two statements still apply.
