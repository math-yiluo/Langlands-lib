# The global metaplectic tensor product

The module `Langlands.Covering.GlobalMetaplecticTensorProduct` defines the spaces of functions in
Takeda's construction of the global metaplectic tensor product, and the predicate that a space of
functions on the preimage `M̃(𝔸)` of a block Levi subgroup is a metaplectic tensor product of
automorphic representations of the block covers `GL̃_{r_1}(𝔸), …, GL̃_{r_k}(𝔸)` with respect to a
character of the centre. It contains definitions and their membership lemmas only; it proves no
property of the construction.

All declarations are in the namespace `Langlands.Covering.GenuineAutomorphic`.

## The setting

`E` is a topological group with a group homomorphism `p : E →* AdelicGL K r` for a number field
`K`, `B : BlockShape r` an ordered block shape `r = r_1 + ⋯ + r_k`, `n` a natural number,
`s : RationalGL K r →* E` a lift of the rational points with
`hs : p.comp s = AdelicGL.rational K r`, `ι : A →* E` an embedding with `p ∘ ι = 1` and
`ε : A →* ℂˣ` a character. The module `Langlands.Covering.GenuineBlockCovers` provides the
preimage `M̃ = coveredLevi p B`, the block covers `GL̃_{r_i}(𝔸) = coveredBlock p B i` with their
projections, coefficient embeddings and rational lifts, Takeda's subgroups
`H_i = coveredBlockRationalPowerSubgroup p B n s hs i` and
`H = coveredLeviRationalPowerSubgroup p B n s hs`, and the ordered product
`coveredBlockProduct p B n s hs : (∀ i, H_i) → H`.

For a Kazhdan–Patterson cover `GL̃_r(𝔸)` of degree `n`, these are Takeda's groups
`H_i = GL_{r_i}(K) GL̃^{(n)}_{r_i}(𝔸)` and `H = M(K) M̃^{(n)}(𝔸)`.

## Irreducibility under right translation

- `IsRightTranslationInvariant V`: a space `V` of complex functions on a group `G` is stable under
  right translation `Whittaker.rightTranslation ℂ G`, `(g · φ)(x) = φ (x * g)`.
- `IsIrreducibleRightTranslationInvariant V`: `V` is nonzero, stable, and its only stable
  subspaces are `⊥` and `V`. This is algebraic irreducibility, as for smooth representations; no
  topology is involved.

## The tensor product of the restricted representations

Let `V i` be a space of functions on `GL̃_{r_i}(𝔸)`; in Takeda's construction it is an automorphic
subrepresentation `π_i`.

- `blockRestriction p B n s hs i (V i)` is Takeda's `σ_i = π_i ‖ H_i`: the restrictions to `H_i` of
  the functions in `V i`.
- `blockRestrictionTensor p B n s hs V` is the span of the functions
  `(h_i)_i ↦ ∏_i φ_i (h_i)` on `∏_i H_i` with `φ_i ∈ σ_i`: the space `V_{σ_1} ⊗ ⋯ ⊗ V_{σ_k}` of
  functions on the direct product.
- `metaplecticTensorRestriction p B n s hs V` is Takeda's `σ = σ_1 ⊗̃ ⋯ ⊗̃ σ_k`: the functions `F`
  on `H` whose pullback `F ∘ coveredBlockProduct p B n s hs` lies in that span
  (`mem_metaplecticTensorRestriction`).

Takeda shows that each function in `V_{σ_1} ⊗ ⋯ ⊗ V_{σ_k}` factors through the surjection
`H_1 × ⋯ × H_k → H` (Takeda 2016, Proposition 5.2; Takeda 2017, p. 213), and defines `V_σ` as the
space of the functions so obtained on `H`. When the ordered product is surjective, a function on
`H` is determined by its pullback, so `metaplecticTensorRestriction` consists exactly of the
functions on `H` obtained by this descent, and it is Takeda's `V_σ` when every function of the
tensor space descends. If the ordered product were not surjective, the definition would not
constrain the values off its image; Takeda's construction concerns the surjective case. The
module does not prove the surjectivity or the descent.

## Induced functions and Takeda's `Π`

Takeda considers the smooth induced representation `Π = Ind_H^{M̃(𝔸)} σ` of functions
`f : M̃(𝔸) → V_σ` with `f(h m) = σ(h) f(m)`, and the map `f ↦ f̃` with `f̃(m) = f(m)(1)`
(Takeda 2017, (3.12) and (3.13)). Since `σ(h)` is right translation, `f̃(h m) = f(m)(h)`, so the
function `h ↦ f̃(h m)` on `H` is `f(m)`, which lies in `V_σ`. Conversely, a function `Φ` on `M̃`
such that `h ↦ Φ(h m)` lies in `V_σ` for every `m` is `f̃` for `f(m) = (h ↦ Φ(h m))`, and this `f`
satisfies `f(h' m) = σ(h') f(m)`. The map `f ↦ f̃` is injective. This algebraic argument uses
only that `V_σ` is a space of functions on `H` stable under right translation by `H`, on which `H`
acts by right translation; it identifies the maps `f : M̃ → V_σ` with `f(h m) = σ(h) f(m)` with the
functions `Φ` on `M̃` all of whose translates restrict to `H` inside `V_σ`. The module realizes
induced representations as such functions on `M̃`, with regularity conditions imposed on `Φ`:

- `leviInducedFunctions H S`, for a subgroup `H` of `M̃` and a space `S` of functions on `H`, is
  the space of functions `Φ` on `M̃` that are continuous, of finite level and with smooth
  archimedean slices (`HasFiniteLevel` and `IsArchimedeanSmooth` for `coveredLeviProjection p B`,
  the restriction of `p` to `M̃`, as in `Langlands.Covering.GenuineLeviAutomorphicForms`), such
  that for every `m` the function `h ↦ Φ(h m)` on `H` lies in `S` (`mem_leviInducedFunctions`).
  The regularity conditions are relative to the projection: finite level is right invariance
  under every element of a neighbourhood of the identity of `M̃` lying over the finite adeles,
  and an archimedean slice describes `Φ` along the elements near the identity lying over
  `GL_r(K_∞)`. When `S` is stable under right translation by `H`
  (`IsRightTranslationInvariant S`), so that it is a representation of `H`, `f ↦ f̃` identifies
  the space with the maps `f : M̃ → S` satisfying `f(h m) = h · f(m)` whose evaluations `f̃` at the
  identity satisfy these regularity conditions. The definition accepts any space `S`, and the
  condition is still defined for it, but without this stability it has no interpretation as an
  induced representation: for `H ≠ 1`, the span of the function on `H` that is `1` at the identity
  and `0` elsewhere is not stable under right translation.
- `metaplecticInducedFunctions p B n s hs V` is `leviInducedFunctions H σ`. For Takeda's adelic
  covers it is the realization of his `Π(π_1, …, π_k)` by the functions `f̃` of (3.13), in the
  sense explained next. In Takeda's setting `σ` is stable under right translation by `H`; the
  module does not prove this.

### Comparison with smooth induction

The conditions of `leviInducedFunctions H S` concern the scalar function `f̃` and are relative to
`p`, while the smooth induced representation `Ind_H^{M̃(𝔸)} S` consists of the maps `f : M̃ → S`
with `f(h m) = h · f(m)` that are smooth on `M̃` as maps into `S`, for a topology on `S`. Three
conditions connect the two.

1. The projection. Suppose that `E` is a topological group and that `p` is continuous and open
   with discrete kernel. This holds for the projection `GL̃_r(𝔸) → GL_r(𝔸)` of Takeda's adelic
   covers, whose kernel is `μ_n`. Then the restriction of `p` maps a neighbourhood of the identity
   of `M̃` homeomorphically onto a neighbourhood of the identity of `M(𝔸)`, so `M̃` is locally the
   product of the preimage of `M(K_∞)`, a Lie group locally isomorphic to `M(K_∞)`, and the
   totally disconnected preimage of `M(𝔸_f)`. A map `f` on `M̃` is smooth when it is right
   invariant under an open subgroup of the preimage of `M(𝔸_f)` and, for every `m`, the map
   `y ↦ f(m y)` on the preimage of `M(K_∞)` is smooth near the identity. Finite level of `f̃` is
   right invariance under such an open subgroup, and an archimedean slice of `f̃` at `m` describes
   `f̃(m y)` for `y` near the identity in the preimage of `M(K_∞)`. The regularity conditions on
   `f̃` are thus the smoothness of `f̃` on `M̃`.
2. The subgroup. Let `C` be the identity component of the preimage in `M̃` of `M(K_∞)`, embedded
   in `M(𝔸)` with trivial finite components. Conjugation by an element of `M̃` preserves this
   preimage and fixes the identity, so `C` is normal in `M̃`. Suppose that `C ⊆ H`. For Takeda's
   `H = M(K) M̃^{(n)}(𝔸)` with `n > 0` this holds: `p(C)` lies in the identity component of
   `M(K_∞)`, whose block determinants are positive at the real places and arbitrary nonzero
   numbers at the complex places, hence `n`-th powers of ideles with trivial finite components;
   so `C ⊆ M̃^{(n)}(𝔸)`. The same holds for any subgroup containing `H`, such as `Z H` below.
3. The coefficient space. Suppose that `S` is stable under right translation by `H` and carries a
   locally convex topology in which evaluation at the identity is continuous and, for every
   `v ∈ S`, the orbit map `c ↦ c · v` of `C` is smooth.

Under these three conditions `f ↦ f̃` is a bijection from the smooth maps `f : M̃ → S` with
`f(h m) = h · f(m)` onto `leviInducedFunctions H S`, so that this space realizes
`Ind_H^{M̃(𝔸)} S`. If `f` is smooth, so is `f̃`, because evaluation at the identity is continuous
and linear. Conversely, let `Φ ∈ leviInducedFunctions H S` and `f(m) = (h ↦ Φ(h m))`. For `y`
lying over `M(𝔸_f)` in the neighbourhood given by the finite level of `Φ`,
`f(m y)(h) = Φ(h m y) = Φ(h m) = f(m)(h)`. For `y ∈ C`, `m y m⁻¹ ∈ C ⊆ H`, so the covariance
gives `f(m y) = (m y m⁻¹) · f(m)`; conjugation by `m` is a continuous automorphism of the Lie
group `C`, hence smooth, so `y ↦ f(m y)` is smooth on `C` by condition 3. Takeda's proof of
Proposition 3.16 makes the same reduction (Takeda 2017, p. 216): at an archimedean place the Lie
algebra of `M̃(F_v)` is that of `M̃^{(n)}(F_v)`, so the smoothness of an induced function follows
from that of the vectors of the inducing representation. Takeda gives `V_σ` no topology. In any
case `metaplecticInducedFunctions p B n s hs V` is, for his adelic covers, the space of the
functions `f̃` for the maps `f : M̃ → V_σ` with `f(h m) = σ(h) f(m)` and `f̃` smooth on `M̃`, which
is how `Π` enters (3.13); it is the image of the smooth induced representation whenever `V_σ`
carries a topology as in condition 3. The module does not prove this comparison.

The conditions on `p` and on `H` cannot be dropped.

- An arbitrary subgroup `H`. Take `K = ℚ`, `r = 1` with one block, and `E = GL_1(𝔸_ℚ)` with `p`
  the identity, so that `M̃ = E` and the kernel is trivial. Let `H` be the group of the ideles
  `h_j` with archimedean component `e^j` and all finite components `1`, for `j ∈ ℤ`, and let
  `S = ℓ²(H)`, a space of functions on `H` stable under right translation, with its Hilbert
  space topology; point evaluations are continuous and `H` acts continuously. Here `C` is the
  group of positive real ideles with trivial finite components, which does not lie in `H`. For
  `j ≥ 1` let `t_j = 2^{-j-2}` and choose smooth functions `η_j` on `ℝ` with `η_j(t_j) = 1` and
  pairwise disjoint compact supports in `(0, 1/4)`. The function
  `Φ(m) = Σ_{j ≥ 1} η_j(log|m_∞| − j)` is a locally finite sum, hence continuous, smooth along
  the archimedean factor and invariant under the finite ideles. For each `m`, `Φ(h_i m)` can be
  nonzero only if the fractional part of `log|m_∞|` lies in the support of `η_j` for
  `j = i + ⌊log|m_∞|⌋`, so `h ↦ Φ(h m)` has at most one nonzero value and lies in `S`. Thus
  `Φ ∈ leviInducedFunctions H S`. The map `f` with `f̃ = Φ` has `f(1) = 0`, while the value of
  `f(m_j)` at `h_j` is `η_j(t_j) = 1` for the idele `m_j` with archimedean component `e^{t_j}`
  and finite components `1`. Since `m_j → 1`, `f` is not continuous as a map into `S`.
- A projection with a non-discrete kernel. Take `K = ℚ`, `r = 1` with one block,
  `E = 𝔸_ℚ^× × ℝ` with `p` the first projection and the rational lift `γ ↦ (γ, 0)`; then `p` is
  continuous and open and `M̃ = E`. The group `E` is the product of the Lie group `ℝ^× × ℝ` and
  the totally disconnected group `𝔸_{ℚ,f}^×`, and `Φ(a, t) = e^{i t}` is a character of `E`,
  smooth in the usual sense: smooth on the Lie factor and invariant under the other. Take `H = E`
  and `S` the line spanned by `Φ`, with its unique Hausdorff topology. Conditions 2 and 3 hold,
  `C` being the product of `ℝ` and the positive real ideles with trivial finite components, and
  `Φ = f̃` for the map
  `f(m) = Φ(m) Φ`, which is smooth and satisfies `f(h m) = h · f(m)`. But the elements
  `(1, t)` with `t` small lie over the identity, hence over the finite adeles, and `Φ` is not
  invariant under them, so `Φ` is not of finite level and does not lie in
  `leviInducedFunctions H S`.

## Central characters and `Π(τ_ω)`

Let `Z` be the centre of `E` (for a cover `E = GL̃_r(𝔸)`, Takeda's `Z_{GL̃_r(𝔸)}`) and `τ ⊆ σ`.
Takeda extends `τ` to the representation `τ_ω` of `Z H` on which `Z` acts by a character `ω`
extending the character by which `Z ∩ H` acts on `τ` (Lemma 3.17), and forms
`Π(τ_ω) = Ind_{Z H}^{M̃(𝔸)} τ_ω ⊆ Π` (Takeda 2017, p. 218). For `f` in this induced space and
`z ∈ Z`, `f̃(z m) = (τ_ω(z) f(m))(1) = ω(z) f̃(m)`; conversely, a function `Φ` in
`leviInducedFunctions H τ` with `Φ(z m) = ω(z) Φ(m)` is `f̃` for `f(m) = (x ↦ Φ(x m))` on `Z H`.
This identification is algebraic, as in the previous section; for a general `p`, `Z ∩ M̃` takes
the place of `Z`, and the regularity conditions are those of `leviInducedFunctions`.

- `coveredLeviCenter p B` is the subgroup `Z ∩ M̃` of `M̃`, the preimage of the centre of `E`
  under the inclusion of `M̃`, and `coveredLeviCenterCharacter ω`, for
  `ω : Subgroup.center E →* ℂˣ`, is the restriction of `ω` to it.
- `leviCentralCharacterFunctions ω` is the underlying space of
  `Whittaker.equivariantFunctions (coveredLeviCenter p B) (coveredLeviCenterCharacter ω)`
  (from `Langlands.Representation.Whittaker.Algebraic`, for the group `M̃`): the functions `Φ` on
  `M̃` with `Φ(z m) = ω(z) Φ(m)` for every central `z` lying in `M̃` and every `m`
  (`mem_leviCentralCharacterFunctions`).
- `centralCharacterInducedFunctions p B n s hs τ ω` is
  `leviInducedFunctions H τ ⊓ leviCentralCharacterFunctions ω`. When `τ` is stable under right
  translation by `H` and `Z ∩ H` acts on it by `ω`, `f ↦ f̃` identifies it with the maps `f` from
  `M̃` to the space of the extension `τ_ω` of `τ` to `(Z ∩ M̃) H` satisfying
  `f(x m) = τ_ω(x) f(m)` whose evaluations `f̃` satisfy the regularity conditions of
  `leviInducedFunctions`. For Takeda's adelic covers it is therefore the realization of his
  `Π(τ_ω)` by functions on `M̃`, in the sense of the comparison with smooth induction above, which
  applies to `Z H` because `Z H` contains `H`. In the example of that comparison with a
  non-discrete kernel, `E` is commutative, so `Z = E`; with `H` now Takeda's subgroup, `τ`
  spanned by the restriction of `Φ` to `H` and the character `ω = Φ`, the smooth induced
  representation `Ind_{Z H}^{E} τ_ω` is the line spanned by `Φ`, while `centralCharacterInducedFunctions p B n s hs τ ω` contains no
  nonzero multiple of `Φ`.

## The metaplectic tensor product

`IsGlobalMetaplecticTensorProduct p B n s hs ι hι ε hp V ω W`, for `hp : IsOpenMap p`, holds when

- each `V i` is an automorphic subrepresentation of `GL̃_{r_i}(𝔸)`
  (`IsAutomorphicSubrepresentation` of `Langlands.Covering.GenuineAutomorphicForms` for
  `coveredBlockProjection p B i`, the coefficient embedding `coveredBlockCoefficient p B ι hι i`,
  the character `ε` and the rational lift `coveredBlockRationalLift p B s hs i`), and
- there is a space `τ ≤ metaplecticTensorRestriction p B n s hs V` of functions on `H`,
  irreducible under right translation by `H`, on which every central element `z` of `E` lying in
  `H` acts by the scalar `ω z`, such that
- `W ≤ centralCharacterInducedFunctions p B n s hs τ ω` and `W` is irreducible under right
  translation by `M̃`.

Since `τ` is stable under right translation by `H` and `Z ∩ H` acts on it by `ω`,
`centralCharacterInducedFunctions p B n s hs τ ω` is here the space of the previous section; for
Takeda's adelic covers it realizes his `Π(τ_ω)`.

For Takeda's adelic covers this is his Definition 3.21; for a general `p` it is the same
algebraic prescription with the regularity conditions of `leviInducedFunctions`. In Definition
3.21, `W` is an irreducible subrepresentation `π_ω` of `Π(τ_ω)` for an
irreducible `τ ⊆ σ` and a character `ω` of the centre extending the central character `ω_τ` of
`τ` on `Z ∩ H`, written `π_ω = (π_1 ⊗̃ ⋯ ⊗̃ π_k)_ω`. Takeda's standing assumption on the `π_i` in
the global construction is that they are automorphic subrepresentations realized in spaces of
automorphic forms (Takeda 2017, p. 211); his existence results use the complete reducibility of
`σ` (Proposition 3.11), which is proved through Proposition 3.9, stated for irreducible
representations. The predicate does not require the `V i` to be irreducible.

## Cuspidality along the blocks

With `[IsTopologicalGroup E]`, `[CompactSpace (AdeleQuotient K)]` and a family `U i` of
`UnipotentLiftFamily (coveredBlockProjection p B i) (coveredBlockRationalLift p B s hs i)`,
`leviCuspidalFunctions p B s hs U` is the space of functions `Φ` on `M̃` such that for every block
`i` and every `m ∈ M̃` the function `x ↦ Φ(x m)` on `GL̃_{r_i}(𝔸)` lies in
`cuspidalFunctionsImage (U i)` of `Langlands.Covering.GenuineCuspForms`: it is continuous, left
invariant under the restricted lift of `GL_{r_i}(K)`, and its constant terms along every proper
maximal block shape of `GL_{r_i}` vanish.

Within one block, vanishing along the standard maximal block parabolic subgroups gives vanishing
along every proper standard block parabolic subgroup `P` of `GL_{r_i}`: `P` lies in a standard
maximal one `Q`, the unipotent radical of `Q` lies in that of `P`, and the constant term along `P`
is an integral of the constant term along `Q`. Other parabolic subgroups are conjugate to
standard ones by rational elements. For Takeda's covers the splitting over the adelic points of a
unipotent radical is unique, since these points form a divisible group and the kernel `μ_n` is
finite, so the lift of a conjugate radical is the conjugate by the lifted rational element, under
which the functions are left invariant.

A unipotent radical of a proper parabolic subgroup of `M` is a product `N = N_1 × ⋯ × N_k` with
`N_i` a unipotent radical of a parabolic subgroup of `GL_{r_i}`, at least one of them proper. The
constant term of `Φ` along `N` is an iterated integral over the factors `N_i(K) \ N_i(𝔸)`, so it
vanishes when the constant terms along every single block vanish, and these single-block constant
terms are among the constant terms along proper parabolic subgroups of `M`. For the genuine
automorphic forms on `M̃` of `Langlands.Covering.GenuineLeviAutomorphicForms`, which are
continuous and left invariant under the rational Levi, membership in `leviCuspidalFunctions`
therefore expresses cuspidality on `M̃` as in the proof of Takeda's Proposition 3.14. The module
does not formalize this comparison.

## Sources and provenance

- S. Takeda, “Remarks on metaplectic tensor products for covers of GL_r,” Pacific J. Math. 290
  (2017), 199–230: notation `π ‖ H`, the representation of `H` on the restrictions of the
  functions in `V_π`, p. 201 (PDF p. 4); the centre `Z_{GL̃_r(R)}`, (2.2), p. 202 (PDF p. 5);
  the global construction: `π_i` automorphic subrepresentations, `H_i` and `σ_i = π_i ‖ H_i`,
  p. 211 (PDF p. 14); (3.10), the descent of `V_{σ_1} ⊗ ⋯ ⊗ V_{σ_k}` to `H` and Proposition 3.11,
  p. 213 (PDF p. 16); (3.12), (3.13) and Proposition 3.14 with the constant-term computation along
  `N = N_1 × ⋯ × N_k`, p. 214 (PDF p. 17); the archimedean smoothness step in the proof of
  Proposition 3.16, p. 216 (PDF p. 19); Lemma 3.17, p. 217 (PDF p. 20); `τ_ω` and `Π(τ_ω)`,
  p. 218 (PDF p. 21); Definition 3.21, p. 219 (PDF p. 22). Registered source
  `takeda-2017-remarks-metaplectic-tensor-products` (printed page = PDF page + 197).
- S. Takeda, “Metaplectic tensor products for automorphic representations of GL̃(r),” Canad. J.
  Math. 68 (2016), 179–240: Proposition 5.2, pp. 215–216 (PDF pp. 37–38), the descent of tensor
  products of genuine functions through the surjection (5.1) and their left invariance under
  `M(F)`. Registered source `takeda-2016-metaplectic-tensor-products-automorphic-gl` (printed
  page = PDF page + 178).

## Scope of the derived formulation

Takeda's representations are abstract smooth representations realized in spaces of functions, for
Kazhdan–Patterson covers. The module works with an arbitrary topological group over
`GL_r(𝔸_K)`; it realizes `σ` as functions on `H` through the ordered product, the induced
representations as functions on `M̃` through `f ↦ f̃`, regularity through continuity, finite
level and the archimedean slices of `Langlands.Covering.GenuineAutomorphicForms` relative to the
projection, and cuspidality on `M̃` through the block covers. The identification of the induced
functions with smooth induction holds under the three conditions of the comparison above (a
projection that is continuous and open with discrete kernel, a subgroup `H` containing the
identity component `C`, and smooth orbit maps of `C` on the coefficient space), which hold for
Takeda's adelic covers and his subgroup `H` once `V_σ` carries such a topology; it can fail
otherwise, and the module does not prove it.
It does not state Takeda's results: that `Π` consists of automorphic forms on `M̃(𝔸)` (3.13), the
cuspidality statement of Proposition 3.14, the existence of irreducible subrepresentations
(Propositions 3.16 and 3.20), or the local–global compatibility and uniqueness of Theorem 3.23.
