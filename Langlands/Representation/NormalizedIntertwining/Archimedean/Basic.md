# Unnormalized local intertwining operators between block inductions of `GL_N(ℝ)` and `GL_N(ℂ)`

## Sources

- C. Mœglin and J.-L. Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
  (1989), §I.1, printed pp. 606–607. For a block shape `N = N_1 + ⋯ + N_m`, irreducible
  representations `π_i` of `GL_{N_i}(F)` and `s ∈ ℂ^m`, MW put
  `π_i[s_i] = π_i ⊗ |det|^{s_i}` and `I(π, s) = I(π[s])`, the normalized induction from
  the standard upper block parabolic. For `σ ∈ S_m` they define `σM`, `σπ` and `σs`, with
  `(σπ)_i = π_{σ⁻¹(i)}` and `(σs)_i = s_{σ⁻¹(i)}`. With `F` carrying the Haar measure
  self-dual for `ψ`, they introduce the unnormalized intertwining operator
  `M(σ, π, s) : I(π, s) → I(σπ, σs)`, depending meromorphically on `s ∈ ℂ^m`, and the set
  `inv(σ) = {(i, j) : 1 ≤ i < j ≤ m, σ(i) > σ(j)}`. MW treat archimedean and
  non-archimedean `F` together; this module is the case `F = ℝ` and `F = ℂ`.
- J. Arthur, *Intertwining operators and residues I. Weighted characters*, J. Funct. Anal.
  84 (1989), §1, printed p. 27: for an irreducible representation the standard
  intertwining integral, defined by a convergent integral when the real part of the
  parameter lies far enough in the positive chamber, continues analytically to a
  meromorphic function of the parameter (Arthur refers to Harish-Chandra, Knapp–Stein and
  Shahidi). Theorem 2.1, (R6), printed p. 29: for archimedean `F` the normalized
  operators, on each `K`-type of the compact picture, are rational functions of the
  parameter.
- J. Bernstein and B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*,
  Israel J. Math. 199 (2014), 45–111 (arXiv:0812.1684v3), Theorem 10.6: every
  Harish-Chandra module has a unique smooth Fréchet globalization of moderate growth (the
  Casselman–Wallach theorem). It is used below to see that the growth condition on blocks
  excludes no irreducible representation.

## Definitions

Throughout, `F` is `ℝ` or `ℂ` (any `RCLike F`), `GL_n(F)` is the Library's real Lie group
`Langlands.GeneralLinear n F` with the model `matrixModel F n`, `K = unitaryCompact F n` is
`O(n)` for `F = ℝ` and `U(n)` for `F = ℂ`, and `B : BlockShape N` is a block shape
`N = N_1 + ⋯ + N_m`.

### Blocks

- `Block F n` is a representation of `GL_n(F)` realized on functions: a space `space` of
  smooth complex functions on `GL_n(F)` stable under right translation by every element of
  `GL_n(F)` and under the right derivative `rightDerivative` along every real direction
  `X ∈ 𝔤𝔩_n(F)`, all of moderate growth (`moderateGrowth`): for each `f` in the space there
  are `C` and `k` with `|f(g)| ≤ C ‖g‖_H^k` for all `g`, where
  `‖g‖_H = max(1, ‖g‖, ‖g⁻¹‖)` is the Library's `unitHeight` for the operator norm on
  matrices. The group acts by right translation.

The growth condition is what makes the intertwining integral below converge. Without it a
block could be realized by matrix coefficients `g ↦ λ(π(g) v)` for a linear functional `λ`
that is not continuous, and such functions can grow exponentially on `GL_n(F)`; for
instance, from a discrete series of `GL_2(ℝ)` one gets realizations for which the integral
`∫ f(w_σ⁻¹ n(x) g) dx` defining `M(σ, π, s)` on `GL_3(ℝ)` diverges for every `s`. With the
condition, for a `K`-finite `f ∈ I(π, s)` the slices `slice_k(f)`, `k ∈ K`, lie in a
finite-dimensional space of functions of moderate growth on the Levi subgroup, which gives
the polynomial bound in the usual proof of absolute convergence when `Re(s_i - s_j)` is
large for the inverted pairs `(i, j)`.

The condition loses no irreducible representation. Every irreducible admissible
`(𝔤, K)`-module `V` is the `(𝔤, K)`-module of a block: let `V^∞` be its smooth Fréchet
globalization of moderate growth (Casselman–Wallach; Bernstein–Krötz, Theorem 10.6), `λ` a
nonzero continuous functional on `V^∞`, and take the space of coefficients
`g ↦ λ(π(g) v)`, `v ∈ V^∞`. Moderate growth of `V^∞` bounds `|λ(π(g) v)|` by a constant
times a power of `‖g‖_H`. For the smooth vectors of a continuous Banach representation of
`GL_n(F)` the same bound is the Library's `exists_norm_le_unitHeight_pow` and
`exists_seminorm_le_unitHeight_pow`. The map `v ↦ λ(π(·) v)` is injective, since its kernel
is a closed invariant subspace whose `K`-finite vectors form a proper submodule of the
irreducible `V`; so the `K`-finite functions of this block form a `(𝔤, K)`-module
isomorphic to `V`.

- `Block.KFinite` is the space of `K`-finite functions of a block (the Library's
  `kFiniteFunctions`); `Block.gkRep` is the action of `K` on it by right translation
  (`kFiniteRep`), and `Block.gkLie` the action of `ℂ ⊗_ℝ 𝔤𝔩_n(F)` by right derivatives
  (`kFiniteLie`). Together they are the `(𝔤, K)`-module of the block.
- `Block.IsIrreducibleAdmissible`: this `(𝔤, K)`-module is irreducible and admissible, in
  the sense of the Library's `IsIrreducibleGKModule` and `IsAdmissibleGKModule`.
  Unitarizability of blocks is the Library's `IsRealUnitarizableGKModule` or
  `IsComplexUnitarizableGKModule` of this `(𝔤, K)`-module, supplied for each field by the
  module `Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor`.
- `Blocks F B` is a family of blocks `π_i` of `GL_{N_i}(F)`, and `permutedBlocks σ π` is
  MW's `σπ`, with block `i` equal to `π_{σ⁻¹(i)}`, a family for the permuted shape
  `permutedShape B σ` (MW's `σB`). `permutedShape` and `permutedParameter` (MW's `σs`) are
  those of the module `Langlands.Representation.NormalizedIntertwining.Basic`.

### The induced representation `I(π, s)`

- `leviProduct π` is `π_1 ⊗ ⋯ ⊗ π_m`, realized on functions on the block Levi
  `M = GL_{N_1}(F) × ⋯ × GL_{N_m}(F)` (`B.Levi F`): the span of the products
  `m ↦ ∏_i v_i(m_i)` with `v_i` in the space of `π_i`. This is the algebraic tensor
  product.
- `inducingCharacter B s` is the character `m ↦ ∏_i |det m_i|_F^{s_i} δ_P(m)^{1/2}` of `M`,
  with `|·|_F` the normalized absolute value (`normalizedDeterminantAbs`) and
  `δ_P(m)^{1/2} = ∏_i |det m_i|_F^{(∑_{j > i} N_j - ∑_{j < i} N_j)/2}`
  (`blockHalfExponent`), the square root of the modulus character of the standard upper
  block parabolic `P = M U`.
- `slice B s f g` is the function `m ↦ (inducingCharacter B s m)⁻¹ f(m g)` on `M`. For
  `f ∈ I(π, s)` it is the value `f(g) ∈ π_1 ⊗ ⋯ ⊗ π_m`, realized as a function on `M`.
- `iteratedRightDerivative F Xs f` is `R(X_1) ⋯ R(X_k) f` for a word `Xs` of real
  directions, and `covariantFunctions π s` is the space of functions invariant under left
  translation by the unipotent radical `U` (`B.unipotentSubgroup F`) all of whose slices
  lie in `leviProduct π`.
- `inducedSpace π s` is `I(π, s)`: the smooth functions `f` on `GL_N(F)` all of whose
  iterated right derivatives lie in `covariantFunctions π s`. Such an `f` satisfies
  `f(m u g) = ∏_i |det m_i|^{s_i} δ_P(m)^{1/2} φ_g(m)` with `φ_g ∈ π_1 ⊗ ⋯ ⊗ π_m`. The
  theorems `rightTranslation_mem_inducedSpace` and `rightDerivative_mem_inducedSpace` show
  that `G` and its real Lie algebra act on it.
- `inducedKFinite π s`, `inducedRep π s` and `inducedLie π s` are the `K`-finite functions
  of `I(π, s)` and their `(𝔤, K)`-module, built as for blocks. Requiring the values in the
  algebraic tensor product costs nothing on `K`-finite vectors. For a `K`-finite vector
  `f` and `k ∈ K` the value `slice_k(f)` is finite under `K ∩ M`, and for admissible `π_i`
  the `K ∩ M`-finite vectors of the completed tensor product are the algebraic tensor
  product of the `K`-finite vectors of the `π_i`. The value at any other point is a Levi
  translate of one of these: writing `g = m u k` with `m ∈ M`, `u ∈ U`, `k ∈ K`,
  `slice_g(f)(m') = χ_s(m) · slice_k(f)(m' m)` with `χ_s = inducingCharacter B s`, and the
  algebraic tensor product of the spaces of the `π_i` is stable under right translation by
  `M`.

### Maps of `(𝔤, K)`-modules

- `InducedMap π s π' s'` is the space of maps of `(𝔤, K)`-modules from the `K`-finite
  functions of `I(π, s)` to those of `I(π', s')`: the Library's submodule
  `Langlands.Archimedean.HarishChandraPair.coefficientIntertwiners` (module
  `Langlands.Representation.Archimedean.RelativeCohomologyMaps`) of linear maps commuting
  with the actions of `K` and of `ℂ ⊗_ℝ 𝔤𝔩_N(F)`, applied to `inducedRep` and `inducedLie`
  of the two inductions. Its membership condition is unfolded into these two commutation
  conditions by the Library's `HarishChandraPair.mem_coefficientIntertwiners`. These are the
  intertwining maps between the actual induced representations required of every value of
  the operators.

### The compact picture and meromorphic families

- `CompactChart F B` is the fixed space of functions on `K × M`, and `compactRestriction f`
  sends `f ∈ I(π, s)` to `k ↦ slice B s f k`. Since `GL_N(F) = P K`, a function of
  `I(π, s)` is determined by its compact restriction, and the space of compact
  restrictions does not depend on `s`.
- `MeromorphicFamily π π' θ θ'` is a presentation of a family of maps
  `A(t) : I(π, θ t) → I(π', θ' t)`, `t ∈ ℂ^ι`, along parameter maps `θ`, `θ'`. It consists
  of an entire denominator `den`, not identically zero; numerators `num t ∈ InducedMap`;
  and a linear map `chartNumerator t` on the compact chart, entire in `t` at every input
  and every point of `K × M`, through which `num t` acts on compact restrictions
  (`chart`). The family presented is `A(t) = den(t)⁻¹ num(t)` wherever `den(t) ≠ 0`:
  `IsRegularAt` is `den(t) ≠ 0`, and `value t` is `den(t)⁻¹ • num t`.
- For a property `IsPresentation` of presentations, `IsHolomorphicAt IsPresentation t`
  says that some presentation with the property is regular at `t`, and
  `IsValueAt IsPresentation t A` that `A` is `value t` of such a presentation.
- `IsRestrictionOf θ₀ P₀ Q` says that `Q` presents `t ↦ A(θ₀ t)` for the family `A`
  presented by `P₀`, along a continuous map `θ₀ : ℂ^κ → ℂ^ι`: the points `t` with
  `den₀(θ₀ t) ≠ 0` are dense and `den₀(θ₀ t) • Q.num t = Q.den t • P₀.num (θ₀ t)` for
  every `t`. `IsRestrictedPresentation IsPresentation θ₀` is the property "restriction
  along `θ₀` of some presentation with `IsPresentation`".

A presentation uses one entire denominator for all `K`-types at once. This is the
archimedean counterpart of the single polynomial denominator of the `p`-adic rational
families; Arthur's (R6) describes the operators on each `K`-type separately. Existence of
such presentations is a separate assertion.

### Weyl representatives and the standard intertwining integral

- `titsSign F τ`, `titsLift F τ`, `weylRepresentative F B σ` and `inversionRadical F B σ x`
  are the Tits lift `t(τ) e_j = (-1)^{d_j(τ)} e_{τ(j)}` (with `d_j(τ)` the Library's
  `titsExponent`), the Weyl representative `w_σ = t(blockPermutation σ⁻¹)`, and the element
  `n(x) = 1 + X` of `N_σ = U_{σB} ∩ w_σ U⁻ w_σ⁻¹` with coordinates `x ∈ F^{InversionCoordinates B σ}`.
  They follow the conventions of the module
  `Langlands.Representation.NormalizedIntertwining.Basic`, whose Markdown gives their
  composition and inversion properties, with `F = ℝ` or `ℂ` in place of a `p`-adic field.
- `IsIntertwiningIntegral μ σ π s A`: for every `K`-finite `f ∈ I(π, s)` and every
  `g ∈ GL_N(F)`, the integral `∫ f(w_σ⁻¹ n(x) g) dx` over the coordinates of `N_σ`, each
  with the Haar measure `μ` on `F`, converges absolutely and equals `(A f)(g)`.
- `IsUnnormalizedPresentation μ σ π P`: `P` presents MW's `M(σ, π, ·)` for the Haar measure
  `μ`. For some real `c`, at every `s` with `Re(s_i - s_j) > c` for all
  `(i, j) ∈ inv(σ)` (the Library's `permutationInversions`), `P` is regular at `s` and its
  value is the convergent intertwining integral. The parameter maps are `θ = id` and
  `θ' = permutedParameter σ`.

The intertwining integral is the scalar integral `∫ f(w_σ⁻¹ n(x) g) dx` of functions on
`GL_N(F)`; agreement with it on the region of convergence is part of the definition of a
presentation.

## Remarks

- Two presentations of `M(σ, π, ·)` agree after clearing denominators: their compact chart
  numerators are entire in `s` and agree on an open set, hence everywhere, and compact
  restriction is injective. So values at regular points do not depend on the
  presentation. This module does not prove this.
- This module contains definitions together with the facts used to state them (the
  stability of `I(π, s)` under right translations and right derivatives, and the
  linearity of iterated right derivatives). It does not prove that presentations of
  `M(σ, π, ·)` exist.
