# Archimedean Lemma I.8 for discrete series, Proposition I.9 on segments and segment quotients

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentInputs`. It
states three results for `GL_N(F)`, `F = ℝ` or `ℂ`, taken from Mœglin–Waldspurger, *Le spectre
résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989) (`moeglin-waldspurger-1989-residual-spectrum`, PDF
page = printed page − 603). All three are used in the proof of §I.11 (printed pp. 640–643),
whose assertions before the Proposition are `GenericSegmentImageStatement` in the module
`Langlands.Representation.NormalizedIntertwining.Archimedean.GenericSegmentImage`.

The setting is that of `Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`: a
`Block F n` is a representation of `GL_n(F)` on a space of smooth functions of moderate
growth, its `(𝔤, K)`-module is that of its `K`-finite functions, `I(π, s)` is the
`(𝔤, K)`-module of the block induction `inducedKFinite`, and MW's normalized operators
`N(σ, π, s)` are given by `IsNormalizedHolomorphicAt` and `IsNormalizedValue` for an archimedean
parameter system `S` (`realParameterSystem` for `ℝ`, `complexParameterSystem` for `ℂ`) and the
additive character `ψ_c`, `c ∈ Fˣ`. A discrete series block is an irreducible admissible block
`δ` with `IsDiscreteSeriesBlock S δ t` for some `t`: its Langlands parameter is a single
discrete block, MW's discrete series of §I.3 (printed pp. 610–611). Write `π[x]` for the twist
by `|det|^x` and `×` for normalized parabolic induction. Each definition `…For F S` is stated
for one parameter system, and the matching `…Statement` is the conjunction of the real and
complex cases.

The segment representations are given as blocks with `IsSegmentQuotient J δ k hd h a`
(module `Archimedean.Presentations`): the `(𝔤, K)`-module of `J` is irreducible and
admissible and is a quotient of `δ[a + k] × δ[a + k − 1] × ⋯ × δ[a]` through a surjective map
of `(𝔤, K)`-modules. For a discrete series `δ` this product is in Langlands position
(decreasing exponents), and its irreducible quotient is MW's `J(δ, a, a + k)` (§I.2 (1),
printed p. 609, and §I.5, printed p. 612).

## `DiscreteSeriesSegmentDiagramFor`

Let `π_1, …, π_m` be discrete series blocks, `π_i` of `GL_{n_i+1}(F)`. Given `k_i ∈ ℕ`, put
`b_i = k_i / 2`, `p_i = k_i + 1`, `r = ∑ᵢ p_i` and `N = ∑ᵢ p_i(n_i + 1)`. Let `π` be the
family with `p_i` consecutive copies of each `π_i` (`segmentBlocks`) and `w` the reversal of
the order within each segment (`segmentReversal`).

Let `x_i` be real and `J_i` a block of `GL_{p_i(n_i+1)}(F)` with
`IsSegmentQuotient (J i) (π i) (k i) _ rfl (x i)`, so that `J_i` realizes
`J(π_i, x_i, x_i + k_i)`. Put `μ(t)_i = t_i + x_i + b_i` for `t ∈ ℂ^m`, and let `λ(t)` list
the segments `(b_i + μ(t)_i, …, −b_i + μ(t)_i) = (x_i + k_i + t_i, …, x_i + t_i)`
(`segmentParameter k (μ t)`). Let `I(J, t)` be `J_1[t_1] × ⋯ × J_m[t_m]` (`inducedKFinite` on
`segmentBlockShape`). In MW's notation, where `J_i` is centred at `0`, our `J_i` is
`J(π_i, −b_i, b_i)[x_i + b_i]`; MW's parameter is `μ(t)`, and `I(J, t)` is MW's `I(J, μ(t))`.
Given `σ, w' ∈ S_r` and `s ∈ ℂ^m`, put `π' = w'^{-1} π` and `λ'(t) = w'^{-1} λ(t)`. Assume

- (a) `Re(λ'(s)_{j₁} − λ'(s)_{j₂}) > −1` for `j₁ < j₂` among the `r` positions;
- (b) `σ` is increasing on the positions of each segment in `π`;
- (c) `Re(μ(s)_i − μ(s)_j) > −1` for `i < j`.

Then there are injective maps of `(𝔤, K)`-modules `E(t) : I(J, t) → I(ww'π', ww'λ'(t))`, all
induced by a single linear map of the compact charts (functions on `K × M`), such that wherever
`N(w, w'π', w'λ'(t))` has a value, that value and `E(t)` have the same image.

Write `H₁, …, H₅` for the restrictions along `t ↦ λ'(t)` (`IsRestrictedPresentation`) of the
normalized families `N(w', π', ·)`, `N(w, w'π', ·)`, `N(ww', π', ·)`, `N(σw, w'π', ·)` and
`N(σww', π', ·)`. The sixth family is `N_σ(t) = N(σ, ww'π', ww'λ'(t)) ∘ E(t)`; its presentations
are the meromorphic families `Q` for which some presentation `P₆` of the restriction of
`N(σ, ww'π', ·)` satisfies `P₆.den(t) · Q.num(t) f = Q.den(t) · P₆.num(t) (E(t) f)` as functions
on `GL_N(F)`, for every `t` and `f ∈ I(J, t)`. Holomorphy at a point means that some
presentation has nonvanishing denominator there; a value is the value of such a presentation.

- (i) Wherever all six families are holomorphic, their values `A₁, …, A₅, A_σ` satisfy
  `A₃ = A₂ ∘ A₁` and `A₅ = A₄ ∘ A₁`, and `E(t) h = A₂ f` implies `A_σ h = A₄ f`. These maps
  land in induced spaces described by different (equal) parameters, so Lean compares them as
  functions on `GL_N(F)`.
- (ii) All six families are holomorphic at `s`; for every value `A₃` of `H₃` and `A_σ` of
  `N_σ` there, the image of `A₃` is `E(s)(I(J, s))` and `A_σ ≠ 0`.

This is the diagram of Lemma I.8 (i)–(ii) (printed pp. 633–634) in the form used in §I.10
(printed pp. 639–640) and §I.11 (printed pp. 640–643), and it has the same conclusions as
`SegmentDiagramFor` in `Archimedean.SegmentDiagram` (MW §I.11, Proposition). It differs from
`SegmentDiagramFor` in three ways. The blocks `π_i` are discrete series, the one-factor case
of the presentations in §I.11 with `v = 0`, so that `e(J) = 1` and `ε = 1`. The `J_i` are
given as irreducible quotients of the standard products, which for discrete series `π_i` are
the images `J(π_i, −b_i, b_i)` of the longest normalized operators by §I.2 (1). And the
segments sit at arbitrary real positions `x_i`, through the change of variable `μ`; (c) is
MW's condition (c) in the variable `μ(s)`. The regularity of the operators out of
`I(π', λ'(s))` uses (a), as in §I.10 and §I.11. For MW's hypothesis (P), absorb the imaginary
parts of `μ(s)_i` into unitary twists of `π_i` and consider the segments with endpoints
`a_i = Re μ(s)_i − b_i` and `d_i = Re μ(s)_i + b_i`. As in §I.10 (printed pp. 639–640), if the
triples for `i < j` are linked and the `j`-th segment dominates the `i`-th, then
`a_j ≥ a_i + 1` and `d_j ≥ d_i + 1`; averaging gives `Re(μ(s)_j − μ(s)_i) ≥ 1`, excluded by
(c). Thus linked pairs occur in the order required by (P), which is the use of (c) cited in
§I.11 (printed p. 642).

## `SegmentHeadProductIrreducibleFor`

Let `δ_1, …, δ_q` be discrete series blocks, `δ_l` of `GL_{N_l}(F)` (a block shape `C` of
`n`). Let `v_l` be real with `|v_l| < 1/2`, `a ∈ ℝ`, `k ∈ ℕ` and `b = a + k`. Let `J_l` be a
block with `IsSegmentQuotient (J l) (δ l) k _ rfl (v l + a)`, realizing
`J(δ_l, v_l + a, v_l + b)`. Then the `(𝔤, K)`-module of `J_1 × ⋯ × J_q`, the induction
`inducedKFinite J 0` on `scaledShape C (k + 1)` (sizes `(k + 1) N_l`, total size `(k + 1) n`),
is irreducible (`IsIrreducibleGKModule`).

The Proposition of §I.9 (printed p. 638) gives irreducibility of the product of the
`J(δ_l, a_l, b_l)` for pairwise unlinked triples. In the application in §I.11 (printed p. 642),
both endpoint differences between the `l`-th and `l'`-th segments are `v_l − v_{l'}`. Since
`|v_l − v_{l'}| ≤ |v_l| + |v_{l'}| < 1`, the separation required for linkage cannot occur,
which gives the pairwise hypothesis of §I.9.

## `SegmentQuotientExistenceFor`

For a discrete series block `δ` of `GL_d(F)`, `d > 0`, `k ∈ ℕ` and `a ∈ ℝ`, there is a block
`J` of `GL_{(k+1)d}(F)` with `IsSegmentQuotient J δ k _ rfl a`. Mathematically
`δ[a + k] × ⋯ × δ[a]` is a standard module in Langlands position and has the unique
irreducible quotient `J(δ, a, a + k)` (MW §I.2 (1), printed p. 609, and §I.5, printed p. 612;
MW realize it as the image of the longest normalized operator). The statement asserts that
this irreducible admissible `(𝔤, K)`-module is the `(𝔤, K)`-module of some block, a space of
smooth functions of moderate growth on `GL_{(k+1)d}(F)` stable under right translations and
right derivatives. This is the existence clause in `GenericSegmentImageFor`.
