# The normalized induced representation of a linear real reductive group

Module `Langlands.Representation.RealReductive.InducedRepresentation`, namespace
`Langlands.RealReductive.ParabolicPair`. Design note
`notes/representation/real-reductive-groups-design.md`, D6.2.

## Setting

`R : RealReductiveGroup 𝔸 G` is a linear real reductive group, `P : ParabolicPair R` a parabolic
pair with split part `𝔞`, `M = P.zeroLeviSubgroup` the group `⁰Z_G(A)`, `σ` a Hilbert
representation of `M` (not necessarily unitary or irreducible) and `ν ∈ 𝔞*_ℂ`
(`P.ComplexDual`). The module `Induction` defines:

- the smooth vectors `normalizedInductionSmooth P σ ν` of the induced picture of
  `Ind_{MAN}^G(σ ⊗ e^ν ⊗ 1)`: the functions `F : G → σ.Space`, smooth along one-parameter
  subgroups, with `F(g m a n) = a^{-(ν+ρ_P)} σ(m)⁻¹ F(g)` for `m ∈ M`, `a ∈ A`, `n ∈ N`; and the
  left translation action `normalizedInductionTranslation P σ ν g : F ↦ F(g⁻¹ ·)` on them;
- the Hilbert space `normalizedInductionSpace P σ ν`, the closure in `L²(K, σ.Space)` (for the
  normalized Haar measure of `K`) of the restrictions to `K` of the smooth vectors, with the
  inclusion `normalizedInductionEmbed` of the smooth vectors, whose range is dense
  (`denseRange_normalizedInductionEmbed`). Its norm is `‖F‖² = ∫_K ‖F(k)‖² dk`.

The module `InductionRepresentation` defines the homomorphism
`normalizedInductionRep P σ ν : G →* (normalizedInductionSpace P σ ν →L[ℂ] _)`: the operator of
`g` is the bounded extension of the left translation by `g` from the dense smooth vectors
(`normalizedInductionRep_embed`). It also proves that this homomorphism is jointly continuous
(`isContinuousRepresentation_normalizedInductionRep`).

## Definitions

- `normalizedInduction P σ ν : HilbertRepresentation G` is **the normalized induced
  representation** `Ind_{MAN}^G(σ ⊗ e^ν ⊗ 1)`. Its space is `normalizedInductionSpace P σ ν`,
  its action `normalizedInductionRep P σ ν`, and the continuity field is
  `isContinuousRepresentation_normalizedInductionRep`. For `G : Type v` and `σ.Space : Type w`
  the space lives in `Type (max v w)`, as `L²(K, σ.Space)` does, so the result has type
  `HilbertRepresentation.{v, max v w} G`.

## Results

- `normalizedInduction_space` and `normalizedInduction_action` state the fields of
  `normalizedInduction P σ ν` (both by `rfl`).
- `normalizedInduction_action_embed`: on a smooth vector `F`, the operator of `g` sends
  `embed F` to `embed (translation g F)`. So `G` acts on the smooth vectors by left translation.
- `eq_normalizedInductionRep` (**uniqueness of the action**): any homomorphism
  `π : G →* (normalizedInductionSpace P σ ν →L[ℂ] _)` with `π g (embed F) = embed (translation
  g F)` for every `g` and every smooth vector `F` equals `normalizedInductionRep P σ ν`. The
  proof applies `ext_of_normalizedInductionEmbed` (two bounded operators that agree on the dense
  smooth vectors are equal) to each `g`. In particular, the action of every pair `π` given by
  the second part of `NormalizedInductionStatement` is `normalizedInductionRep P σ ν`.

The module does not use the first part of `NormalizedInductionStatement`: that restriction to
`K` maps `normalizedInductionSpace P σ ν` onto the compact picture `normalizedInductionCompact
P σ`. That part gives the identification of the space with the compact picture.

## Example

Take the example of §1.7 and §2.5 of the design note, as in the Markdown of `Induction`: `G` is
the orthogonal group of `[[0,1],[1,0]]` in `GL₂(ℝ)`, `P = G`, `N = 1`, `ρ_P = 0`, and `P_A = MA`
is the diagonal subgroup, of index two in `G`. For the trivial representation `σ` of `M` and
`ν = 0`, the smooth vectors are the functions on the two-point space `G/P_A`. Their restrictions
to the four-element group `K` already form a closed subspace of `L²(K)`, so the space of
`normalizedInduction P σ 0` is two-dimensional. The operator of `g` is left translation by `g`,
and `J` exchanges the two cosets. The action is not trivial, unlike induction from `P = G`.

## Sources

- Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*, Princeton
  University Press, 1986, Ch. VII, §1, (7.2), printed p. 168 (PDF p. 182): the induced
  representation from `MAN`, with the norm `‖F‖² = ∫_K ‖F(k)‖² dk` and the action
  `F ↦ F(g⁻¹ ·)`; Ch. VII, §2, (3), printed p. 170 (PDF p. 184): continuity of the action.
  Knapp states these for a linear connected reductive group and an irreducible unitary `σ`.
  Here the space and its continuous action are defined for every linear real reductive group
  and every Hilbert representation `σ` of `M`.
