# Eisenstein series on the number field Kazhdan–Patterson cover: inducing data

Kazhdan and Patterson (*Metaplectic forms*, §II.1) build Eisenstein series on their adelic cover
`G̃_𝔸` of `GL_r(𝔸_K)` from quasicharacters `ω` of the subgroup `H̃_{n,𝔸} Z̃_𝔸` of the preimage of
the diagonal torus. The module `Langlands.Covering.KazhdanPatterson.KPEisensteinSeries` defines
this subgroup, the quasicharacters, their real exponents and the dominance condition, the space
`𝓕₀(ω)` of induced functions and the Eisenstein series, first for a general adelic cover of the
shape of `Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicGL` and then for the two number
field Kazhdan–Patterson covers. The generic constructions it specializes are those of
`Langlands.Covering.GenuineEisensteinSeries`. All declarations are in the namespace
`Langlands.KazhdanPatterson`.

## The image of `H̃_{n,𝔸} Z̃_𝔸`

For a number field `K`, natural numbers `r` and `n`, and an integer `c`,
`kpPowerCenterImage K r n c` is the image of the subgroup `torusScalarPowerSubgroup c n r` of
`Fin r → Ideles K` under the diagonal embedding into `GL_r(𝔸_K)`, and
`kpPowerCenterImage_le_parabolic` places it in the standard Borel subgroup.
`torusScalarPowerSubgroup` is the Library's subgroup of
`Langlands.Covering.KazhdanPatterson.KPTorusCenterDecomposition`, defined for any commutative
group `U` and here taken for `U` the ideles. It is `scalarPiSubgroup` of
`Langlands.Covering.KazhdanPatterson.TorusMaximalIsotropic` for the subgroup of `n`-th powers and
the subgroup of scalars `δ` with `δ ^ (r - 1 + 2rc)` an `n`-th power: its elements are the tuples
`g` for which some such `δ` has every quotient `gᵢ / δ` an `n`-th power. These are the tuples
`(δ vᵢⁿ)ᵢ`, products of a constant tuple with value such a scalar idele `δ` and of the `n`-th
power of an idele tuple `v`.

This is the image in `GL_r(𝔸_K)` of the subgroup `H̃_{n,𝔸} Z̃_𝔸` of Kazhdan and Patterson for the
cover with twist parameter `c`. They define `H̃_{n,𝔸}` and `Z̃_𝔸` as the elements of the adelic
cover all of whose local components lie in `H̃_{n,v}` and `Z̃_v` respectively. Locally, `H̃_n` is
the preimage of the group `H_n` of `n`-th powers of diagonal matrices (§I.1), and the centre `Z̃`
of the cover of `GL_r(F)` is the preimage of the scalar matrices `z I` with `z^(r-1+2rc)` an
`n`-th power in `F^×` (Proposition 0.1.1). In the Library, `cover_mem_center_iff_scalar_power` of
`Langlands.Covering.KazhdanPatterson.CoverCenter` proves this description of the centre for
covers whose torus cocycle is `torusPairing H c`. An idele `x` has `x_v` an `n`-th power in
`K_v^×` at every place `v` exactly when `x` is the `n`-th power of an idele: if `x_v = y_v^n` at
every place, then at the almost all places where `x_v` is a unit, `y_v` is a unit too, so
`(y_v)` is an idele. Applied to the diagonal entries and to `z^(r-1+2rc)`, this identifies the
images of `H̃_{n,𝔸}` and `Z̃_𝔸` with the `n`-th powers of diagonal idele matrices and with the
scalar matrices `δ I` with `δ ^ (r - 1 + 2rc)` the `n`-th power of an idele. Both subgroups
contain the kernel of the projection, so `H̃_{n,𝔸} Z̃_𝔸` is the preimage of the product of their
images, which is `kpPowerCenterImage K r n c`. This identification is explained here; it is not a
Lean statement.

## Setting

As in `Langlands.Covering.KazhdanPatterson.KPMetaplecticForms`, `n` is a positive integer
(`[NeZero n]`), `A` a commutative group, and `D : RestrictedProductCocycleData` a family of local
central extensions of `GL_r(K_v)` by `A`, trivial on the tame levels `adelicTameLinearLevel`.
`D.cocycle.Extension` is the adelic cover, `kpNumberFieldAdelicProjection D` its projection to
`AdelicGL K r`, `inl D.cocycle` the inclusion of the coefficients, and `D.adelicTopology` its
quotient topology. The integer `c` is a separate argument; the definitions give the objects of
the source when `D` is a Kazhdan–Patterson cover with twist parameter `c`, as in the
specializations of the last section.

## Definitions for a general cover

- `kpPowerCenterPreimage D c` is the preimage of `kpPowerCenterImage K r n c` under the
  projection: the subgroup `H̃_{n,𝔸} Z̃_𝔸`. `kpPowerCenterPreimage_le_borelPreimage` places it in
  the preimage `borelPreimage` of the Borel subgroup, and `inl_mem_kpPowerCenterPreimage` shows
  that it contains the coefficients.
- `kpEisensteinSeries D σ f g`, for a homomorphism `σ : RationalGL K r →* D.cocycle.Extension`, is
  `genuineEisensteinSeries σ (BlockShape.singletons r) f g`: the sum
  `∑_{γ ∈ B(K) \ GL_r(K)} f(σ(γ) g)` over the rational cosets of the Borel subgroup, as a `tsum`.
- `IsKPEisensteinExponent D c ω λ`, for `ω : kpPowerCenterPreimage D c →* ℂˣ` and `λ : Fin r → ℝ`,
  says `‖ω(m)‖ = ∏ᵢ ‖tᵢ‖^{λᵢ}` whenever `m` lies over the diagonal matrix with idele entries `t`,
  where `‖tᵢ‖` is the idele norm `IdeleAbsoluteValue.full K`, the product of the normalized local
  absolute values of `Langlands.Global.IdeleAbsoluteValue`.
- `IsKPEisensteinDominant λ` says `λᵢ - λᵢ₊₁ > 1` for consecutive coordinates.
- `IsKPEisensteinCharacter D c σ ε ω`, for a character `ε : A →* ℂˣ`, says that `ω` is
  continuous for the subspace topology of `D.adelicTopology`, that
  `ω(inl a) = ε(a)` for every coefficient `a`, and that `ω(m) = 1` whenever `m` equals
  `σ(t)` for a rational diagonal matrix `t`.
- `kpEisensteinSections D c σ hOpen hπ hA hσ ω` is the space `𝓕₀(ω)`: the intersection of
  `borelInducedFunctions` for the projection, the lift family
  `kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`, the subgroup `kpPowerCenterPreimage D c`
  and the character `ω`, with `rationalTorusInvariantFunctions σ`. Its elements are the
  continuous functions `f` on the cover that are smooth in the archimedean directions, have
  finite level, and satisfy `f(m g) = ω(m) δ_B^{1/2}(m) f(g)` for `m ∈ H̃_{n,𝔸} Z̃_𝔸`,
  `f(u g) = f(g)` for `u` in the lifts of the adelic unipotent radicals of the standard maximal
  block parabolic subgroups, and `f(σ(t) g) = f(g)` for rational diagonal `t`. The hypotheses
  `hOpen`, `hπ`, `hA` and `hσ` are those of `kpNumberFieldUnipotentLiftFamily` in
  `KPMetaplecticForms`: the local extensions are topological groups whose lifted levels are open
  at almost every place and whose projections are local homeomorphisms, the coefficients are
  killed by `n`, and `σ` lifts the rational embedding.

## The two Kazhdan–Patterson covers

`kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs` of
`Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicCover` is the adelic Kazhdan–Patterson
cover with coefficients `rootsOfUnity n K` built from the arithmetic Hilbert symbol and the twist
parameter `c`; `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData` is the cover built from the
Hilbert symbol of Kazhdan and Patterson, the inverse pairing. With the premises `hcoeff` and
`hTor`, each has the rational splitting `kpNumberFieldAdelicRationalLift`, which lifts the
rational embedding by `kpNumberFieldAdelicProjection_rationalLift`. For each cover the module
defines, with the same `c` in the cover and in `kpPowerCenterPreimage`, `σ` the rational
splitting, and `hA` the fact that every `n`-th root of unity is killed by `n`:

- `kpNumberFieldEisensteinSeries`, the Eisenstein series `kpEisensteinSeries`;
- `IsKPNumberFieldEisensteinCharacter`, the predicate `IsKPEisensteinCharacter`, for a
  character `ε : rootsOfUnity n K →* ℂˣ`;
- `kpNumberFieldEisensteinSections`, the space `kpEisensteinSections`, which also takes the local
  topologies and the hypotheses `hOpen` and `hπ` for that cover.

The names without prefix use the arithmetic symbol; the same three names in the namespace
`Langlands.KazhdanPatterson.WeilHilbertSymbol` use the symbol of the source.

## Comparison with the source

- **Quasicharacters.** Kazhdan and Patterson consider the set `Ω` of quasicharacters `ω` of
  `H̃_{n,𝔸} Z̃_𝔸` with `ω ∘ i = ε` that are trivial on `H*_k ∩ (H̃_{n,𝔸} Z̃_𝔸)`, where `H*_k` is the
  image of the rational diagonal torus under the splitting and `ε` is a fixed injective character
  of the `n`-th roots of unity. `IsKPEisensteinCharacter` is this condition, for any character
  `ε`; the source's case is an injective `ε` on `rootsOfUnity n K`.
- **Exponents.** The source remarks that there are `σ(ω) = ∑ σ_α(ω) α` in the real span `Φ(ℝ)` of
  the roots and `τ ∈ ℝ` with `|ω(h)| = ∏_α ‖p_𝔸(h)^α‖^{σ_α(ω)} ‖det p_𝔸(h)‖^τ`. In diagonal
  coordinates the right side is `∏ᵢ ‖tᵢ‖^{λᵢ}` with `λ = σ(ω) + τ (1, …, 1)`, where `σ(ω)` is
  written in the coordinates of `ℝ^r`, in which `Φ(ℝ)` is the hyperplane of coordinate sum zero.
  Conversely `λ` determines `τ` as the mean of its coordinates and `σ(ω) = λ - τ (1, …, 1)`. So
  `IsKPEisensteinExponent D c ω λ` holds exactly for the `λ` corresponding to the pair
  `(σ(ω), τ)`. The existence of such a `λ` for every `ω ∈ Ω` is the remark of the source; the
  module does not prove it.
- **Dominance.** The source's convergence condition is that `σ(ω) - ρ` lies in the dominant Weyl
  chamber, `ρ` the half sum of the positive roots. Its pairing with the simple coroot
  `e_i - e_{i+1}` is `λᵢ - λᵢ₊₁ - 1`, since `τ (1, …, 1)` pairs to zero and `ρ` pairs to `1`.
  `IsKPEisensteinDominant` takes the open chamber, with strict inequalities.
- **Transformation law.** The source defines `𝓕₀(ω)` by
  `f₀(b g) = (ω₀ μ_𝔸)(b) f₀(g)` for `b ∈ (H*_k H̃_{n,𝔸} Z̃_𝔸) N*_{+,𝔸}`, where `ω₀` is the
  extension of `ω` trivial on `H*_k`, `μ_𝔸 = δ_B^{1/2}`, and `ω₀ μ_𝔸` is trivial on the lift
  `N*_{+,𝔸}` of the unipotent radical `N_+(𝔸)`. Every such `b` is a product `σ(t) m u` with
  `t` rational diagonal, `m ∈ H̃_{n,𝔸} Z̃_𝔸` and `u ∈ N*_{+,𝔸}`, and
  `(ω₀ μ_𝔸)(σ(t) m u) = ω(m) δ_B^{1/2}(m)` because `δ_B^{1/2}` is trivial on rational diagonal
  matrices by the product formula (`IdeleAbsoluteValue.full_diagonalUnits`). So for `ω ∈ Ω` the
  law of the source is the conjunction of the three laws of `kpEisensteinSections`. If `ω` is not
  trivial on `H*_k ∩ (H̃_{n,𝔸} Z̃_𝔸)`, the three laws force `f = 0`, by the same product formula.
- **The unipotent lift.** A continuous homomorphism lifting the adelic unipotent radical of a
  block shape `(a, b)` is unique: two lifts differ by a homomorphism from the additive group of
  `a × b` matrices over `𝔸_K` to the kernel; this group is divisible, since `𝔸_K` is a vector
  space over `ℚ`, and the kernel is killed by `n`, so the homomorphism is trivial. The lifts of
  `kpNumberFieldUnipotentLiftFamily` are therefore the restrictions of the lift `N*_{+,𝔸}` of the
  source, and they generate it, since the radicals of the standard maximal block parabolic
  subgroups generate `N_+(𝔸)` (`Langlands.Covering.GenuineEisensteinSeries` explains this).
- **Regularity.** The source asks for right `K̃_𝔸`-smoothness: for every `g`, the function
  `k ↦ f(g (k × 1))` on `K̃_{𝔸,∞}`, the covering of the archimedean part `K_{𝔸,∞}` of the
  standard maximal compact subgroup, is smooth, and `f` is right invariant under an open subgroup
  of the lifted finite part `K*_{𝔸,f}`. The Lean space asks instead for continuity, archimedean
  smoothness (`IsArchimedeanSmooth`) and finite level (`HasFiniteLevel`), the conditions of
  `Langlands.Covering.GenuineAutomorphicForms`. Suppose that the projection is a local
  homeomorphism with finite kernel, as for the covers of the source, and that `ω` is continuous,
  as `IsKPEisensteinCharacter` requires. Then the two sets of conditions agree for functions with
  the transformation law. Finite level gives the open subgroup, and a smooth archimedean slice at
  `g k₀` gives smoothness of `k ↦ f(g k)` near `k₀`. Conversely, fix `e` in the cover over
  `g = g_∞ g_f`, with archimedean part `g_∞` and finite part `g_f`. For `x` near the identity of
  `GL_r(K_∞)`, the Iwasawa decomposition at the archimedean places writes `g_∞ x = b(x) k(x)`, with
  `b(x)` upper triangular with positive real diagonal entries and `k(x) ∈ K_{𝔸,∞}`, both smooth in
  `x`. As an adelic matrix with identity finite components, the diagonal part `t(x)` of `b(x)`
  has every coordinate positive at the archimedean places and `1` at the finite places, so every
  coordinate is the `n`-th power of an idele, and `t(x)` lies in `kpPowerCenterImage K r n c`.
  Lift `t(x)`, the unipotent part of `b(x)` and `k(1)⁻¹ k(x)` continuously in `x`, the last
  factor to `k̃(x) ∈ K̃_{𝔸,∞}`; since the kernel is discrete, the product of
  the lifts, in the order of `g x = t(x) u(x) (k(1) g_f) (k(1)⁻¹ k(x))` with `u(x)` the unipotent
  part, with a fixed element `e₀` over `k(1) g_f` in the third place, chosen to give `e` at
  `x = 1`, is the lift `e y` of `g x` near `e`. The
  transformation law gives `f(e y) = ω(t̃(x)) δ_B^{1/2}(t(x)) f(e₀ k̃(x))`, with `t̃(x)` the lift of
  `t(x)`. The first factor is smooth in `x`: the identity component of the preimage of the
  positive archimedean diagonal matrices is isomorphic to a real vector space, and the continuous
  character `ω` is smooth there. The last factor is smooth by right `K̃_{𝔸,∞}`-smoothness. Together
  with the invariance under the open subgroup of `K*_{𝔸,f}`, this also gives continuity. The
  Iwasawa factor has to be taken in the archimedean variables at fixed finite component, because
  the law applies only to factors in `(H*_k H̃_{n,𝔸} Z̃_𝔸) N*_{+,𝔸}`. A global decomposition
  `GL_r(𝔸_K) = B(𝔸_K) K_𝔸` with the Borel factor in this smaller group does not exist in general.
  For `K = ℚ(√-5)`, `n = r = 2` and `c = 0`, the diagonal coordinates of that group lie in
  `K^× (𝔸_K^×)²`, so the determinant of each of its elements times an element of `K_𝔸` has a
  square ideal class. The class group has order two, so a diagonal matrix whose determinant idele
  has the nontrivial ideal class is not such a product. This comparison is not formalized.
- **The Eisenstein series.** The source sums `f₀(γ g)` over `γ ∈ B*_k \ G*_k`, the images of
  `B(K) \ GL_r(K)` under the splitting. `kpEisensteinSeries` sums over `B(K) \ GL_r(K)` with
  representatives chosen by `Quotient.out`. For `f ∈ 𝓕₀(ω)` the term does not depend on the
  representative once `f` is left invariant under `σ(B(K))`; this invariance follows from the
  torus law and from `lift_rational` of `UnipotentLiftFamily`, which identifies `σ` on rational
  unipotent block matrices with the lifts, but the module does not prove it. Given it,
  `genuineEisensteinSeries_term_eq` and `genuineEisensteinSeries_rational_mul` apply.

The module does not state Lemma II.1.1 (`H*_k H̃_{n,𝔸} Z̃_𝔸` is a maximal abelian subgroup of
`H̃_𝔸`), the convergence of the Eisenstein series, its constant term (Proposition II.1.2) or its
continuation and functional equations (Theorem II.1.3).

## Sources and provenance

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), registered
source `kazhdan-patterson-1984-metaplectic-forms`,
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770):

- §0.1, Proposition 0.1.1, printed p. 42 (PDF p. 9): the centre `Z̃` of the local cover is the
  preimage of the scalars `x I` with `x^(r-1+2rc)` an `n`-th power;
- §I.1, printed p. 57 (PDF p. 24): `H_n = {hⁿ : h ∈ H}`, its preimage `H̃_n`, and `H̃_n Z̃` the
  centre of `H̃`;
- §II.1, printed p. 107 (PDF p. 74): `H̃_{n,𝔸}`, `Z̃_𝔸`, the splitting images `G*_k` and `H*_k`,
  Lemma II.1.1, the quasicharacters `ω` with `ω ∘ i = ε` trivial on `H*_k ∩ (H̃_{n,𝔸} Z̃_𝔸)`, the
  extension `ω₀`, the exponent formula with `σ(ω)` and `τ`, and `μ_𝔸`;
- §II.1, printed p. 108 (PDF p. 75): the set `Ω`, right `K̃_𝔸`-smoothness and the space
  `𝓕₀(ω)`;
- §II.1, printed p. 109 (PDF p. 76): the Eisenstein series and its absolute convergence when
  `σ(ω) - ρ` lies in the dominant Weyl chamber.

The module is derived: it specializes the generic constructions of
`Langlands.Covering.GenuineEisensteinSeries` to the adelic covers of `KPNumberFieldAdelicGL` and
`KPNumberFieldAdelicCover`, with the unipotent lifts of `KPMetaplecticForms` and the diagonal
subgroup `torusScalarPowerSubgroup` of `KPTorusCenterDecomposition`, and writes the
exponent and the dominance condition in diagonal coordinates. PDF page numbers count from one.
