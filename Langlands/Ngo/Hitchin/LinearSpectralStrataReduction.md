# Linear spectral strata from the general normalization statements

`LinearSpectralStrataReductionStatement` is the implication
\[
  \texttt{SpectralNormalizationStatement}\ \Longrightarrow\
  \texttt{NormalizationKernelStatement}\ \Longrightarrow\
  \texttt{NormalizationMultidegreeStatement}\ \Longrightarrow\
  \texttt{LinearSpectralStrataStatement},
\]
with all four propositions in the same universe. The conclusion is the
comparison of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Publ. Math. IHÉS 111 (2010), §5.1, pp. 90–91, for the universal linear
spectral curve of §4.4.1, p. 59, as stated in `LinearSpectralStrata`.
The three premises are the general assertions of the same section. The
first is the normalization space of a generically étale curve cover over a
finite type base, with the strata of Serre's defect. The second is the
framed kernel of Picard pullback, whose dimension is Serre's defect. The
third describes Picard components by multidegree. The second and third
concern a reduced projective pure curve over an algebraically closed field.
This module states the implication and proves it. Two further inputs
are theorems of the Library and are used directly. They are
`normalizationUnits`, which proves `NormalizationUnitsStatement`, and
`gmFrameStatement`, which proves `GmFrameStatement`.

## The spectral cover is a generically étale curve cover

Let `rs` be `etaleTargetOpen` of the incidence map `Spectral.incidenceMap D n`.
This map is finite, flat and surjective by the instances `twistedMap_finite`,
`twistedMap_flat` and `twistedMap_surjective`. They transport these
properties of `forgetRoot` (`SpectralRank`) through the twist by `D`.
By `etale_restrict_etaleTargetOpen` it is étale over `rs`. The restricted
parameter `a = regularParameter X rs (evaluation X e)` has generically
regular open equal to the whole of `U = regularBase X rs (evaluation X e)` by
`genericallyRegular_regularParameter`. So `cameralCover_isGenericallyEtaleCurveCover` applies.
By definition the spectral cover `Spectral.π X a` is the cameral cover
of the incidence map at `a`, so this result is the first conjunct.

## The regular base is of finite type

The scheme `A` is locally of finite type and quasi-compact over the field,
hence Noetherian. The open `U` is then Noetherian and in particular
compact. Its structure map is the open immersion followed by that of `A`,
so it is locally of finite type. It is quasi-compact because its source is
compact and its target is affine (`quasiCompact_of_compactSpace`).

## The normalization space

`SpectralNormalizationStatement` applies to `X`, the base `U`, the spectral
curve `Spectral.curve X a` and `Spectral.π X a`, using `Spectral.π_projection`.
It gives the
universal normalization `M` over `p : B ⟶ U.left` together with the defect `δ`. These
supply all the corresponding conjuncts of the conclusion: universality, projectivity
of the normalized family, separatedness of `p`, finite type and
quasi-compactness of `B` over the field and bijectivity on geometric points.
They also give local constancy of the component count and of `δ ∘ p`,
`IsSpectralDelta`, finite range, closed upper levels and locally closed
strata. The remaining assertions of the premise are not needed. These are
the reduced curve family over `B` and the finiteness properties of `p`
itself. The frame equivalence `E` is the one from `gmFrameStatement`.
It is chosen once, before the geometric points, as the conclusion requires.

## The Picard formula on a geometric fibre

For a geometric point `s : Spec K ⟶ U.left`, the premise shows that the fibre
`pullback (Spectral.curve X a).hom s` is reduced, projective and of pure
dimension one over `K`. It also has a normalization family `M₀`, and
`M₀.ξ` is a curve normalization. `IsSpectralDelta` identifies the value
of `δ` at the image of the closed point with `serreDelta` of this
normalization. `spectralPicardFormula_of_normalization` then proves
`SpectralPicardFormula` for any curve normalization `ξ : Z ⟶ Y` of such a
curve `Y`, with `d` equal to its Serre defect, as follows.

- A projective morphism is proper (`StacksIsProjective.isProper`). So `Y` is
  of finite type over the field and locally Noetherian, and the finite
  morphism `ξ` makes `Z` locally Noetherian.
- `normalizationUnits` gives essential surjectivity of pullback of line
  bundles along `ξ`.
- `NormalizationKernelStatement` gives a representation of lines with a
  frame on `Z` by an affine commutative group scheme. Its topological
  Krull dimension is `serreDelta`, which equals `d`.
- `NormalizationMultidegreeStatement` gives an additive isomorphism from
  `lineComponents Y` to `ConnectedComponents Z → ℤ`. It sends the class of
  a line to its multidegree. Composing it with `E.componentsEquiv Y` gives the isomorphism on
  `picardComponents Y (Gm Y.left)`. By
  `GmFrameEquivalence.componentsEquiv_class` a torsor `P` goes to the line
  class of `E.toClass P`. By definition this is the class of the associated line
  `((E.equiv Y.left).inverse.obj P).of`, so its image is
  `normalizationMultidegree Y ξ` of that line.
