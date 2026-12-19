# Matched convolution powers for Kazhdan–Patterson covers of degree one

This module proves the archimedean power assertion of
`Langlands.KazhdanPatterson.KPTraceArchPowersStatement` in the special case of covers of
degree `n = 1`, for every number field `K` (no restriction on its real or complex places)
and every rank `r + 1`. For `n = 1` the group of `n`-th roots of unity is trivial, so each
local cover `B w` of `L w = GL_{r+1}(K_w)` is isomorphic to `L w` through its projection,
and the matching of orbital integrals reduces to composing a linear test with this
isomorphism. The mathematical content is thus the existence of linear convolution powers
with a nonvanishing trace on the source representation, which the Library provides as
`exists_kpSquarePowers` (module `Langlands.Covering.KazhdanPatterson.KPTraceSquarePowers`),
together with bookkeeping of the various Haar measures and central characters.

Throughout, `C : KPTraceCoverData hζ (r+1) c` is cover data of degree one, that is with
`hζ : (primitiveRoots 1 K).Nonempty`; `D = C.datum`, `B w` is the local cover at the place
`w`, `L w = GL_{r+1}(K_w)`, `I` is the set of infinite places of `K`, `J` the archimedean
places of the cover (`kpArchimedeanPlaces K`), and `P = ∏_{i ∈ J} B i`.

## Declarations

General statements:

* `isSmoothInfiniteLocalTest_mul_left hb g`: if `b` is a smooth test at an infinite place
  `v` (`IsSmoothInfiniteLocalTest v b`: smooth in the real or complex chart of
  `GL_n(K_v)`), then so is its left translate `x ↦ b (g x)`.
* `convolutionIntegral_comp_continuousMulEquiv e μ p q y`: for an isomorphism of
  topological groups `e : G ≃ₜ* H` and a measure `μ` on `G`,
  `(p ∘ e) *_μ (q ∘ e) (y) = (p *_{e_* μ} q)(e y)`, where `*_μ` is
  `Langlands.Hecke.convolutionIntegral`.

Covers of degree one:

* `rootsOfUnity_one_eq_one a`: every element of `rootsOfUnity 1 K` is `1`.
* `degreeOne_projection_bijective w`: the projection `B w → L w` is bijective.
* `degreeOneLocalEquiv w` (definition): this projection as an isomorphism of topological
  groups `B w ≃ₜ* L w` (for the topology `C.topology`); `degreeOneLocalEquiv_apply` says it
  is the projection.
* `degreeOneSpread x` (definition): a family `x` of elements of `L (.inr v)`, `v ∈ I`,
  extended by `1` at the finite places; `degreeOneSpread_mul` and
  `continuous_degreeOneSpread` record that it is multiplicative and continuous in each
  coordinate.
* `degreeOneArchEquiv` (definition): the isomorphism of topological groups
  `∏_{v ∈ I} L (.inr v) ≃ₜ* P`, built from the inverses of `degreeOneLocalEquiv` at the
  infinite places.
* `degreeOneInfiniteEquiv` (definition): its composite with the coordinate isomorphism
  `infiniteCoordinates K (r+1)`, an isomorphism of topological groups
  `InfiniteAdelicGL K (r+1) ≃ₜ* P` between `GL_{r+1}(K ⊗ ℝ)` and the product of the
  archimedean covers. `degreeOneInfiniteEquiv_symm_apply y v` computes the `v`-component
  of `degreeOneInfiniteEquiv⁻¹ y` as the projection of `y` at `.inr v`.
* `PlaceCharacters.degreeOne_center hP hc v`: if the characters `ξ`, `η` of the local
  centres satisfy `C.PlaceCharacters χ Ω ξ η` and `(χ, Ω)` is compatible
  (`IsKPCompatibleCentralCharacter`), then at each infinite place `v` the character
  `η (.inr v)` of the centre of `B (.inr v)`, transported to the centre of `L (.inr v)`
  along `degreeOneLocalEquiv`, is `ξ (.inr v)`.
* `degreeOneCoverTest a f` (definition): for weights `a : I → ℝ≥0` and linear tests
  `f w : L w → ℂ`, the covering tests equal to `y ↦ a v · f (.inr v) (projection y)` at an
  infinite place `v` and to `0` at the finite places. `degreeOneCoverTest_inr` restates it
  with `degreeOneLocalEquiv`.
* `degreeOne_inputAt v hq hc hs`: for a continuous, compactly supported smooth test `q` at
  an infinite place `v`, the function `q ∘ projection` is an input test at `.inr v`
  (`kpTraceInputAt`).
* `degreeOne_localTest a f v hc hs`: if `f (.inr v)` is continuous and compactly
  supported, then `f (.inr v)` and `degreeOneCoverTest a f (.inr v)` satisfy the local
  test condition `C.LocalTest (.inr v)`.
* `degreeOne_placeMatch x v F`: for every rational element `x` and every function `F` on
  `L (.inr v)`, the place matching condition `kpTracePlaceMatch` holds between `F` and
  `F ∘ projection` at the star coordinate of `x`: since `x^1 = x` and the projection maps
  the section and the star coordinate back to `x`, the covering orbital integral of
  `F ∘ projection` is the orbital integral of `F`.
* `degreeOnePlaceEquiv` (definition): the bijection `I ≃ J`, `v ↦ .inr v`.
* `degreeOneCoverTest_prod a f y`: the product over `J` of the covering tests at `y ∈ P`
  equals `(∏_v a v) · ∏_{v ∈ I} f (.inr v) (y_v)`, where `y_v` is the `v`-component of
  `degreeOneInfiniteEquiv⁻¹ y`.
* `degreeOne_coverPowers mL hb hF a ha`: let `mL v` be Haar measures on
  `GL_{r+1}(K_v)`, `bb v` smooth tests and suppose the kernels `kpSquarePowerKernel mL hb j`
  form a scaled power family with scale `s` for the Haar measure
  `leftHaarMeasure K (r+1)` of `GL_{r+1}(K ⊗ ℝ)`. If all `a v > 0`, then the covering
  tests `j ↦ degreeOneCoverTest a (kpSquareFamily mL bb j)` satisfy `C.CoverPowers` for
  the pushforward of this Haar measure along `degreeOneInfiniteEquiv`, with scale
  `(∏_v a v) · s`.
* `exists_degreeOneMatchedPowers S` (main theorem; it assumes
  `[CompactSpace (AdeleQuotient K)]`): for cover data `C` of degree one and every linear
  index `S`, every compatible pair of central characters `(χ, Ω)` with `S` of central
  character `χ`, all local characters `ξ`, `η` with `C.PlaceCharacters χ Ω ξ η`, all Haar
  measures `m w`, `p w` on the local centres and all Borel structures as in the target
  statement, there exist Haar measures `μ w` on the local covers, a Haar measure `β` on
  `P`, smooth compact kernels `g j`, linear tests `f j`, covering tests `U j` and scales
  `a`, `b` with `C.MatchedPowers S β m p ξ η μ g f U a b`. Its binders are those of
  `KPTraceArchPowersStatement` after fixing `n = 1`; it needs neither `0 < r` nor the
  hypothesis that `S` is spherical at infinity.

## Proofs

The projection of a degree-one cover is injective because two elements with the same
projection have central parts in `rootsOfUnity 1 K`, hence equal to `1`. The cover data
make the projection a local homeomorphism (`C.proj w`), and a bijective local
homeomorphism is a homeomorphism (`IsLocalHomeomorph.toHomeomorphOfBijective`), giving
`degreeOneLocalEquiv`.

For `PlaceCharacters.degreeOne_center`, every central element of `L (.inr v)` is a scalar
matrix `a` (`scalarCenterContinuousEquiv`). The Library lemma
`PlaceCharacters.infiniteScalarLift` (module
`Langlands.Covering.KazhdanPatterson.KPTraceInfiniteScalarCharacters`) shows that the
infinite scalar lift of `a` is central with `η`-value `ξ(a)`. The projection of this lift
is the projection of `scalarPowerLift _ 1 a`, i.e. the scalar `a^1 = a`, computed through
`kpNumberFieldLocalBruhatEquiv_right` and `projection_scalarPowerLift`; hence the lift is
the preimage of `a` under `degreeOneLocalEquiv`.

For the main theorem one chooses:

* `μ w = haar` on every local cover, and `mL v = (μ (.inr v)).map (degreeOneLocalEquiv)`,
  a Haar measure on `GL_{r+1}(K_v)`;
* by `exists_kpSquarePowers mL S`, smooth tests `bb v` such that the kernels
  `g = kpSquarePowerKernel mL hb` satisfy `KPTraceLinearPowers S g s` (a scaled power family
  for `leftHaarMeasure K (r+1)` whose `0`-th operator on the source representation is
  nonzero);
* for each infinite place `v`, a constant `a v > 0` from `exists_kpTrace_cover_rescaling`
  (module `Langlands.Covering.KazhdanPatterson.KPTraceTensorMatch`) applied to
  `degreeOneLocalEquiv (.inr v)` and the measures `p (.inr v)`, `m (.inr v)`: for
  characters related as in `PlaceCharacters.degreeOne_center`,
  `centerAverage (p) η (a v · (F ∘ e)) = centerAverage (m) ξ F ∘ e`;
* `f = kpSquareFamily mL bb`, `U j = degreeOneCoverTest a (f j)`, and
  `β = (leftHaarMeasure K (r+1)).map degreeOneInfiniteEquiv`.

The linear part is `exists_kpSquarePowers`. The covering powers are
`degreeOne_coverPowers`: by `degreeOneCoverTest_prod` and `kpSquareFamily_realizes`, the
product of the covering tests is `scaledTransport degreeOneInfiniteEquiv (∏_v a v) (g j)`
(module `Langlands.Covering.KazhdanPatterson.KPTraceSmoothingTransport`), so inversion
invariance, the scaled power identity and the smoothing condition transfer from
`leftHaarMeasure K (r+1)` (`kpTraceLinearHaar_inv`, `kpSquarePowerKernel_isScaledPowerFamily`,
`kpTraceSmoothing_smoothCompactKernel`) by `isInvInvariant_map_continuousMulEquiv`,
`IsScaledPowerFamily.transport` and `KPTraceSmoothing.transport`.

For each odd index `j = 2k + 1`:

* the local test conditions are `degreeOne_localTest`, with continuity and compact support
  from `kpSquareFamily_test`;
* the infinite matching uses `kpTraceInfiniteMatch.of_trivial_sign` (allowed since
  `n = 1` is odd); at each infinite place the centre average of the covering test is, by
  the choice of `a v` and `PlaceCharacters.degreeOne_center`, the centre average of
  `f j` composed with the projection, and `degreeOne_placeMatch` concludes;
* the smoothness of the linear tests is `kpSquareFamily_smooth`, and the realisation of
  `g j` by `f j` is `kpSquareFamily_realizes`;
* the archimedean convolution condition at `v` takes the input tests
  `kpLocalSquare ∘ projection` and `kpLocalSquarePower (2k) ∘ projection`
  (`degreeOne_inputAt`, with smoothness from `isSmoothInfiniteLocalTest_kpLocalSquare` and
  `isSmoothInfiniteLocalTest_kpLocalSquarePower`) and the constant `(a v)⁻¹`: by
  `convolutionIntegral_comp_continuousMulEquiv` their convolution for `μ (.inr v)` is the
  convolution for `mL v` of `kpLocalSquare` and `kpLocalSquarePower (2k)` at the
  projection, which is `kpLocalSquarePower (2k+1)` by `kpLocalSquarePower_succ`, that is
  `(a v)⁻¹ · U j (.inr v)`.
