# Inputs for refining the blocks of archimedean normalized operators

Module `Langlands.Representation.NormalizedIntertwining.Archimedean.RefinedIntertwiningInputs`,
for `GL_N(F)` with `F = ℝ` or `ℂ`, in the setting of
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`: blocks are representations
on spaces of smooth functions, `I(π, s)` is the `(𝔤, K)`-module `inducedKFinite π s` of the
block induction, `InducedMap` is its space of maps of `(𝔤, K)`-modules, and a
`MeromorphicFamily` presents a family of maps of `(𝔤, K)`-modules by an entire denominator
`den`, not identically zero, numerators `num t` and a numerator `chartNumerator t` on the fixed
compact chart (functions on `K × M`) that is entire in the parameter at every input and every
point.

The module states two results and does not prove them. Mœglin and Waldspurger use both in
§I.11 (printed p. 641) to compare the normalized operators of a family of blocks with those of
a refinement of the blocks, the comparison the Library states as
`RefinedIntertwiningAtPointStatement` (module `Archimedean.RefinedIntertwiningAtPoint`). Each
`…For F` concerns one field, and the matching `…Statement` is the conjunction of the cases `ℝ`
and `ℂ`. All names are in the namespace `Langlands.NormalizedIntertwining.Archimedean`.

Throughout, `δ[v]` is `δ ⊗ |det|_F^v` for the normalized absolute value
`|x|_F = ‖x‖^{[F:ℝ]}` (`normalizedDeterminantAbs`), and
`IsProductPresentation π C δ v` says that some bijective map of `(𝔤, K)`-modules carries
`I(δ, v) = δ_1[v_1] × ⋯ × δ_r[v_r]` (normalized induction from the standard upper block
parabolic of shape `C`) onto the `(𝔤, K)`-module of `π`.

## Langlands parameters of products: `ProductParameterFor` and the twists

The twists of parameter blocks by `|·|_F^v`, `v ∈ ℝ`:

- `realBlockTwist v` is `RealLeviSlices.twistBlock v`: it sends the character
  `sgn^ε |·|^t` of `ℝ^×` to `sgn^ε |·|^{t+v}`, and the block induced from the character of
  `ℂ^×` with weight `l` and exponent `t` to the block induced from the character with weight
  `l` and exponent `t + v`;
- `complexCharacterTwist v` sends the character `z ↦ (z / ‖z‖)^l ‖z‖^{2t}` of `ℂ^×`
  (weight `l`, exponent `t`) to the character with weight `l` and exponent `t + v`, its
  product with `|z|_ℂ^v = ‖z‖^{2v}`.

`ProductParameterFor F S tw`, for a parameter system `S` and twists `tw`, says: let `π` be an
irreducible admissible block of `GL_n(F)` with a presentation
`π ≅ δ_1[v_1] × ⋯ × δ_r[v_r]` (`IsProductPresentation π C δ v`) by irreducible admissible
blocks `δ_j` and real `v_j`, and let `ds j` be a Langlands parameter of `δ_j`
(`S.IsParameter (δ j) (ds j)`) for every `j`. Then

1. `π` has a Langlands parameter, and
2. every Langlands parameter `es` of `π` is a reordering (`List.Perm`) of the concatenation
   of the lists `(ds j).map (tw (v j))`, `j = 1, …, r`.

The concatenation need not be in Langlands order, while `es` is; hence the reordering.
`ProductParameterStatement` takes `realParameterSystem` with `realBlockTwist` and
`complexParameterSystem` with `complexCharacterTwist`. For these systems `IsParameter b ds`
says that `ds` is in Langlands order (non-increasing real parts of the exponents), has total
rank `n`, and that the standard module of `ds` maps nonzero to the `(𝔤, K)`-module of `b`;
over `ℝ` every induced block of `ds` has positive weight.

### Origin

In the Langlands classification, an irreducible `(𝔤, K)`-module is the unique irreducible
quotient of a standard module in Langlands order. The quotient determines the multiset of
standard data, so ordered lists of those data can differ only within ties of their real
exponents. See Mœglin 1997, §10, Theorem 10a, for `GL_n(ℝ)` and Tadić 2009, §1, for both
`GL_n(ℝ)` and `GL_n(ℂ)`. The Library proves existence for blocks as
`exists_realLanglandsParameter` and `exists_complexLanglandsParameter` (module
`Archimedean.BlockParameterExistence`). The uniqueness up to order used for conclusion 2 is
`RealLanglandsQuotientUniqueStatement`, which the Library states, and
`ComplexLanglandsQuotientUniqueStatement`, which it proves as `complexLanglandsQuotientUnique`.

Write `a_j` for the multiset of the twisted list `(ds j).map (tw (v j))`. Twisting the standard
module for `ds j` shifts every exponent by `v_j` and carries its quotient to `δ_j[v_j] = L(a_j)`
(Tadić 2009, Proposition 1.2). The binary product `L(a_1) × L(a_2)` has `L(a_1 + a_2)` as a
composition factor, where `+` denotes multiset sum (Tadić 2009, Proposition 3.4 over `ℂ`
and Proposition 4.6 over `ℝ`). Induction in stages and exactness of normalized parabolic
induction permit iteration. If `L(a_1 + ⋯ + a_j)` is a composition factor of the first `j`
terms, its product with `L(a_{j+1})` is a subquotient of the first `j+1` terms. Thus
`L(a_1 + ⋯ + a_r)` is a composition factor of the full product. When the product is
irreducible it is isomorphic to that Langlands quotient, so every ordered parameter of it
is a permutation of the concatenation.

In MW's notation, the Langlands subquotient `L = L(δ_1[s_1], …, δ_r[s_r])` of discrete series
`δ_j` has normalizing factors `r(σ, L ⊗ π, t) = ∏_j r(σ, δ_j[s_j] ⊗ π, t)` "par définition"
(§I.2 (5), printed p. 609), since the `L`- and `ε`-factors of `L` are those of the sum of the
parameters of the `δ_j[s_j]`. `ProductParameterFor` gives the same description of the parameter
for any irreducible admissible `δ_j`. Through the Library's pair factors `S.pairL` and
`S.pairEpsilon` of lists of parameter blocks, it is what identifies the normalizing factor of
a block with those of its refinement.

## Pulling families back along induction in stages: `RefinedPullbackFor`

`RefinedPullbackFor F` concerns a block shape `B` of `N` with blocks `π_i`, a refinement
`C : BlockRefinement B` (a block shape `C i` of `B.size i` for every `i`), blocks `δ_{i,j}` of
the shapes `C i` and reals `v_{i,j}`. Its hypotheses are those of
`RefinedIntertwiningAtPointFor`: every `π_i` is irreducible and admissible, every `δ_{i,j}` is
irreducible and admissible, and `π_i ≅ δ_{i,1}[v_{i,1}] × ⋯ × δ_{i,r_i}[v_{i,r_i}]`
(`IsProductPresentation (π i) (C i) (δ i) (v i)`). For a permutation `σ` of the blocks of `B`,
let

- `e = B.flattenBlockEquiv C`, numbering the pairs `(i, j)` consecutively;
- `D` the flattened blocks on `B.flatten C`, `D_{e(i,j)} = δ_{i,j}`;
- `t s` the parameter `(t s)_{e(i,j)} = s_i + v_{i,j}` of `D`, for `s ∈ ℂ^m`;
- `τ = refinedPermutation B C σ`, which moves the list of block `i` whole to the place `σ i`
  and keeps its inner order.

The statement: there are, for every `s`, bijective maps of `(𝔤, K)`-modules

`T₁ s : I(π, s) → I(D, t s)` and `T₂ s : I(σπ, σs) → I(τD, τ(t s))`

such that every `P' : MeromorphicFamily D (permutedBlocks τ D) id (permutedParameter τ)`,
a presentation of a family of maps `I(D, t') → I(τD, τt')` in the parameter `t'` of the
flattened blocks, with `P'.den (t s) ≠ 0` for some `s`, has a pullback
`P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)`, a presentation of a
family of maps `I(π, s) → I(σπ, σs)`, with

- `P.den s = P'.den (t s)` for every `s`;
- `T₂ s (P.num s f) = P'.num (t s) (T₁ s f)` for every `s` and every `f ∈ I(π, s)`;
- for every additive Haar measure `μ` on `F`: if `P'` presents `M(τ, D, ·)` for `μ`
  (`IsUnnormalizedPresentation μ τ D P'`), then `P` presents `M(σ, π, ·)` for `μ`.

The condition `P'.den (t s) ≠ 0` for some `s` is needed because the denominator of a
`MeromorphicFamily` is not identically zero. `RefinedPullbackStatement` is the conjunction of
`RefinedPullbackFor ℝ` and `RefinedPullbackFor ℂ`.

### Origin

*Induction in stages.* MW write, in §I.11 (printed p. 641), `I(π, λ(t)) ≃ I(D, μ(t))`, where
`D` replaces every `π_j` by its discrete series and `μ(t)` replaces each exponent `c + t_j` by
`(c + v_1^j + t_j, …, c + v_q^j + t_j)`. In the present notation, `T₁ s` is the isomorphism of
induction in stages, `Ind_P^G(⊗_i π_i[s_i]) ≅ Ind_P^G(⊗_i Ind(⊗_j δ_{i,j}[v_{i,j}])[s_i]) ≅
Ind_{P_D}^G(⊗_{i,j} δ_{i,j}[s_i + v_{i,j}])`, composed with the presentations of the `π_i`;
the outer twist `|det|^{s_i}` adds `s_i` to every inner exponent of block `i`, which gives
`t s`. The blocks of `σπ` are the `π_{σ⁻¹ i}`, refined by `C (σ⁻¹ i)`, and their flattened
blocks are those of `τD` with the parameter `τ(t s)`, so `T₂ s` is the same construction for
`σπ`. The numerator of the pullback is `P.num s = (T₂ s)⁻¹ ∘ P'.num (t s) ∘ T₁ s` and its
denominator is `P'.den ∘ t`, entire because `t` is affine. On compact pictures, whose images
do not depend on the parameter, `T₁ s` and `T₂ s` do not depend on `s`. To build the chart
numerator on the full source chart, take a linear projection to the `K`-finite compact
picture before applying the compact-picture map of `T₁ s`. For each such input, equivariance
puts the output of the refined numerator in a fixed finite sum of `K`-isotypic components.
These components are finite-dimensional by admissibility, so the pointwise holomorphy
of the refined chart numerator transfers under the fixed linear map of `(T₂ s)⁻¹`.

*The intertwining integrals over `N_σ` and `N_τ`.* `M(σ, π, s)` is the integral
`∫ f(w_σ⁻¹ n(x) g) dx` over the coordinates `x` of `N_σ`, the inverted blocks of `σB` above
the diagonal, each coordinate with the measure `μ` (`IsIntertwiningIntegral`). Since `τ`
keeps the order inside each list, the inversions of `τ` are exactly the pairs of refined
blocks `(e(i,j), e(i',j'))` with `(i, i')` an inversion of `σ`. The refined blocks inside one
block of `B` are never inverted. Cutting the inverted blocks of `σB` along the refinement
just reindexes their matrix entries, so `N_τ = N_σ` with the same product measure. The
coordinate permutations also agree by `refined_blockPermutation`, so their Tits lifts
satisfy `w_τ = w_σ`. Under induction in stages this gives
`T₂ s ∘ M(σ, π, s) = M(τ, D, t s) ∘ T₁ s` on the common convergence cone. The diagram in
MW §I.11 (printed p. 641) uses this compatibility for the normalized operators in its
particular block configuration. The presentations `IsProductPresentation` are isomorphisms
of `(𝔤, K)`-modules. To compare the integrals, whose integrands involve arbitrary translates
of `K`-finite vectors, one can extend those isomorphisms continuously to the smooth
globalizations.

*The convergence cones.* `IsUnnormalizedPresentation μ τ D P'` gives a real `c'` such that for
every `t'` with `Re(t'_a − t'_b) > c'` for all inversions `(a, b)` of `τ`, `P'` is regular at
`t'` and its value is the convergent intertwining integral. For an inversion
`(e(i,j), e(i',j'))` of `τ`,
`Re((t s)_{e(i,j)} − (t s)_{e(i',j')}) = Re(s_i − s_{i'}) + v_{i,j} − v_{i',j'}`.
Choose a nonnegative bound `b` on the absolute values of these finitely many shift
differences. With `c = c' + b`, every `s` with `Re(s_i − s_{i'}) > c` on the inversions of
`σ` has `t s` in the cone of `τ`. There `P` is regular, since
`P.den s = P'.den (t s)`, and its value `(T₂ s)⁻¹ ∘ M(τ, D, t s) ∘ T₁ s` is `M(σ, π, s)`.

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.2 (1)–(5), printed p. 609, and §I.11, printed p. 641
  (`moeglin-waldspurger-1989-residual-spectrum`, PDF page = printed page − 603).
- C. Mœglin, *Representations of GL(n) over the real field*, in T. N. Bailey and
  A. W. Knapp (eds.), *Representation Theory and Automorphic Forms*, Proc. Sympos. Pure
  Math. 61 (1997), pp. 157–166, §10, Theorem 10a, printed p. 164, PDF p. 173
  (`moeglin-1997-representations-gl-real` in the proceedings `bailey-knapp-1997-pspm61`).
- M. Tadić, *GL(n,C)^ and GL(n,R)^*, in *Automorphic Forms and L-functions II. Local
  Aspects*, Contemp. Math. 489 (2009), pp. 285–313, §1 and Proposition 1.2, author's PDF
  p. 7, and Propositions 3.4 and 4.6, author's PDF pp. 13 and 19
  (`tadic-2009-gl-n-c-gl-n-r-unitary-duals`).
