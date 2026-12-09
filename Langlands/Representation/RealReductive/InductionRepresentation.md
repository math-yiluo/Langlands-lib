# The normalized induced representation on its Hilbert space

The module `Langlands.Representation.RealReductive.InductionRepresentation` works with a linear
real reductive group `R : RealReductiveGroup 𝔸 G`, a parabolic pair `P : ParabolicPair R`, a
Hilbert representation `σ` of `M = P.zeroLeviSubgroup` and `ν : P.ComplexDual`. The Hilbert
space `H = P.normalizedInductionSpace σ ν` (module `Induction`) is the closure in
`L²(K, σ.Space)` of the restrictions to `K = R.maximalCompact` of the smooth vectors
`P.normalizedInductionSmooth σ ν`, and `P.normalizedInductionEmbed σ ν` maps a smooth vector to
its restriction, a map with dense range (`denseRange_normalizedInductionEmbed`).

## Definitions

- `normalizedInductionOperator P σ ν g : H →L[ℂ] H`: the bounded extension
  (`LinearMap.extendOfNorm`) along `normalizedInductionEmbed` of
  `F ↦ normalizedInductionEmbed (normalizedInductionTranslation g F)`, the left translation
  `(g F)(x) = F(g⁻¹ x)` of the smooth vectors.
- `normalizedInductionRep P σ ν : G →* (H →L[ℂ] H)`: `g ↦ normalizedInductionOperator P σ ν g`
  as a group homomorphism.

## Results

- `RealReductiveGroup.locallyCompactSpace`: `G` is locally compact.
- `continuous_apply_of_denseRange`: for a topological space `X`, a normed space `E`, a function
  `π : X → (E →L[ℂ] E)` and `e : V → E` with dense range, if every `x` has a neighbourhood on
  which `‖π y‖` is bounded and `x ↦ π x (e v)` is continuous for every `v`, then
  `(x, w) ↦ π x w` is continuous on `X × E`.
- `exists_norm_embed_translation_le`: for compact `C ⊆ G` there is `B ≥ 0` with
  `‖embed (g F)‖ ≤ B ‖embed F‖` for `g ∈ C` and all smooth vectors `F`;
  `exists_norm_embed_translation_le_singleton` is the case of one `g`.
- `normalizedInductionOperator_embed`, `normalizedInductionRep_embed`:
  `normalizedInductionRep P σ ν g (embed F) = embed (g F)` for smooth `F`.
- `ext_of_normalizedInductionEmbed`: two bounded operators on `H` that agree on the image of
  `normalizedInductionEmbed` are equal.
- `exists_opNorm_normalizedInductionRep_le`: for compact `C ⊆ G` there is `B ≥ 0` with
  `‖normalizedInductionRep P σ ν g‖ ≤ B` for `g ∈ C`.
- `continuous_normalizedInductionRep_embed`: `g ↦ normalizedInductionRep P σ ν g (embed F)` is
  continuous for every smooth `F`.
- `isContinuousRepresentation_normalizedInductionRep`: `normalizedInductionRep P σ ν` is a
  jointly continuous representation (`Langlands.Archimedean.IsContinuousRepresentation`).
- `exists_normalizedInductionRep`: there is a jointly continuous `π : G →* (H →L[ℂ] H)` with
  `π g (embed F) = embed (g F)` for all `g ∈ G` and smooth `F`; this is the second conjunct of
  `NormalizedInductionStatement` for fixed `R`, `P`, `σ` and `ν`.

## Proofs

**Extension.** `exists_norm_restrict_translation_le` (module `InductionBound`) bounds
`‖embed (g F)‖ ≤ B ‖embed F‖`, locally uniformly in `g`; replacing `B` by `max B 0` makes it
nonnegative. `LinearMap.extendOfNorm` then extends `F ↦ embed (g F)` to a bounded operator on
the complete space `H` that agrees with it on the image of `embed` (`LinearMap.extendOfNorm_eq`),
with operator norm at most `B` (`LinearMap.opNorm_extendOfNorm_le`). Since the image of `embed`
is dense, a bounded operator is determined by its values there, so `g ↦` the extension is a
group homomorphism because `g ↦ normalizedInductionTranslation g` is.

**Continuity on the dense subspace.** For smooth `F` the map `(g, k) ↦ F(g⁻¹ k)` on `G × K` is
continuous, so `g ↦ (g F)|_K` is continuous into `C(K, σ.Space)`
(`ContinuousMap.continuous_of_continuous_uncurry`), and `ContinuousMap.toLp` is continuous;
the subspace topology on `H` then gives continuity of `g ↦ embed (g F)`.

**Joint continuity.** For `(x, w)` and `ε > 0`, take a neighbourhood `S` of `x` with
`‖π y‖ ≤ C` on `S`, `δ = ε / (4 (C + 1))` and `v` with `dist w (e v) < δ`. Near `(x, w)`,
`dist (π y w') (π x w) ≤ C dist w' (e v) + dist (π y (e v)) (π x (e v)) + C dist (e v) w`,
and the three terms are at most `ε/2`, less than `ε/4` and at most `ε/4`. For the representation, the
neighbourhood is a compact neighbourhood of `g` (`G` is locally compact, being a charted space
over the finite-dimensional `R.lieAlgebra` via `R.expChartedSpace`), with the bound of
`exists_opNorm_normalizedInductionRep_le`.

## Source and provenance

Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples* (Princeton,
1986), Ch. VII, §1, printed p. 168, defines the left translation action of `G` on the induced
picture and its norm (7.2); the Library's `NormalizedInductionStatement` cites §2, (3), printed
p. 170, for the continuity of the action. The extension by density and the continuity argument
are derived here; the joint continuity proof follows the pattern of `isContinuousRepresentation`
in the module `Langlands.Representation.Archimedean.RealPrincipalSeriesHilbertAction`.
