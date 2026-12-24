# The degree-two unitary example without a section

The module `Langlands.Stabilization.Elliptic.UnitaryNonsplit` constructs an elliptic
`ExtensionDatum` (from `Langlands.Stabilization.Elliptic.GaloisDatum`) for the matrix L-group
used in `PairSectionObstruction.md`. Its subgroup `𝓗 ⊆ ᴸG` has no homomorphic section over
`W`. The module also constructs a separate subgroup `ᴸH ⊆ GL₄(ℂ) × W` with the same dual group
and the same outer action, and `ᴸH` does have a section. This is the situation of Kottwitz,
*Stable trace formula: cuspidal tempered terms*, Duke Math. J. 51 (1984), §7.1, where `𝓗` need
not be isomorphic to the L-group of the endoscopic group. It is also why
`GaloisEllipticTriple` (in `Langlands.Stabilization.Elliptic.GaloisTriple`) carries the
L-group of `H` as its own field `galoisGroup` instead of taking it to be `𝓗`.

Compared with `NonsplitExample.md`, which uses the split group `PGL₂` and a nontrivial
cocycle, the example here has trivial cocycle. The obstruction to a section comes from the
nontrivial action of `W` on `Ĝ`.

## Matrices

In `GL₂(ℂ)`:

- `diag2 : ℂˣ × ℂˣ →* GL₂(ℂ)` is `(a, b) ↦ diag(a, b)`, injective and continuous.
- `perm` is the transposition matrix `P = [[0, 1], [1, 0]]`, with `P² = 1`, `det P = -1` and
  `P diag(a, b) P⁻¹ = diag(b, a)` (`perm_conj`).
- `d0 = diag(1, -1)`. `exists_diag2_of_commute` proves that a matrix commuting with `d0` is
  diagonal.
- `theta : GL₂(ℂ) ≃* GL₂(ℂ)` is the involution `θ(g) = det(g)⁻¹ g`. It is continuous and
  satisfies `θ(diag(a, b)) = diag(b⁻¹, a⁻¹)` and `θ(P) = -P`.

In `GL₄(ℂ) = GL_{2+2}(ℂ)`, using the block matrices of `Langlands.Endoscopy.Data.Doubling`:

- `rho = Doubling.graph theta` is the embedding `ρ(g) = diag(g, θ(g))`, which is injective
  and continuous. `swapR = Doubling.swap 2` is the block interchange `R`, with `R² = 1` and
  `R ρ(g) R⁻¹ = ρ(θ(g))` (`swapR_conj`).
- `torusHat` is `T̂ = {ρ(diag(a, b))} = {diag(a, b, b⁻¹, a⁻¹)}`.
- `xElt = X = ρ(P) R` and `qElt = Q = diag(P, P) R`, the permutation matrix of `(1 4)(2 3)`.
  Both act on `T̂` by inversion (`xElt_conj`, `qElt_conj`), so they induce the same
  automorphism of `T̂` (`xElt_conj_eq_qElt_conj`). However `Q² = 1` (`qElt_mul_qElt`), while
  `X² = ρ(-1) ≠ 1` (`xElt_mul_xElt`, `scalar_neg_one_ne_one`).
- `sElt = s = ρ(d0) = diag(1, -1, 1, -1)`. It satisfies `s² = 1`, so it is semisimple
  (`isSemisimple_sElt`, from the separable polynomial `X² - 1`), and it commutes with `X`
  (`commute_sElt_xElt`).

## The L-group

Let `W₀` be a subgroup of `W` of index at most two, given as
`hW₀ : ∀ w w', w ∉ W₀ → w' ∉ W₀ → w * w' ∈ W₀`. Given a homomorphism `q : W →* GL_m(ℂ)` that
normalizes a subgroup `T`, `twisted T q hq` is the subgroup `{(g, w) | g q(w)⁻¹ ∈ T}`. For
`r² = 1`, `coset W₀ hW₀ r hr` is the homomorphism `w ↦ r^{ε(w)}`, where `ε` is the sign
character of `W₀`.

- `lgroup W₀ hW₀ : MatrixLGroup W` is `twisted ρ(GL₂(ℂ)) liftR _`, with `liftR = coset … R`,
  that is `ᴸG = {(ρ(g) R^{ε(w)}, w)}`. It is connected because `GL₂(ℂ)` is
  (`Langlands.Stabilization.Coefficient.connectedSpace_GL`), and its dual group is
  `ρ(GL₂(ℂ))` (`dual_lgroup`). Over `W₀` the action on `Ĝ ≅ GL₂(ℂ)` is trivial, and off
  `W₀` it is `θ`. Since `ᵗg⁻¹ = det(g)⁻¹ J g J⁻¹` with `J = [[0, 1], [-1, 0]]`, `θ` differs
  from `g ↦ ᵗg⁻¹` by an inner automorphism (this is not formalized here). The module
  constructs no group scheme. The matrix group is the one that `PairSectionObstruction.md`
  uses for the quasi-split unitary group in two variables.
- `pairSection_hypotheses hσ` checks, for every `σ ∉ W₀`, the hypotheses of
  `PairSectionObstructionStatement` that concern only the L-group: `ρ` is injective with
  range `Ĝ`, `(R, σ) ∈ ᴸG`, `R² = 1`, and `R ρ(g) R⁻¹ = ρ(det(g)⁻¹ g)`.

## The datum `𝓗`

- `mem_centralizer_iff` identifies the centralizer of `s` in `Ĝ` with `T̂`, which is
  connected, so `connectedComponentIn_centralizer` shows that the identity component of the
  centralizer is `T̂`.
- `extGroup W₀ hW₀` is `𝓗 = {x ∈ ᴸG | s x.1 = x.1 s}`. Its elements over `W₀` are the
  `(t, w)` with `t ∈ T̂` (`fst_mem_torusHat`), and its elements over `w ∉ W₀` are the
  `(t X, w)` with `t ∈ T̂` (`xElt_mem`, `mul_xElt_inv_mem`).
- `datum W₀ hW₀ hopen : ExtensionDatum (lgroup W₀ hW₀)`, for `W₀` open, has subgroup `𝓗`,
  element `s` and constant cocycle `1`. The subgroup is closed in `ᴸG` because it is defined
  there by the equation `s g = g s`. Every element of `𝓗` commutes with `s`, which is the
  condition `conj` for the trivial cocycle. `𝓗 ∩ Ĝ = T̂`
  (`mem_datum_dual`). The outer action is trivial on the open subgroup `W₀`, over which `𝓗`
  consists of elements of `T̂`.

## Results

- `datum_isElliptic hopen hτ`: if some `τ ∉ W₀` exists, the datum is elliptic. An element of
  `T̂` that centralizes `𝓗` commutes with `X`, so by `exists_of_commute_xElt` it is
  `ρ(diag(a, b))` with `a² = b² = 1`. On the identity component of this finite set the
  entries `a` and `b` are `1`. `entry_eq_one_of_mem_connectedComponentIn` proves this by
  separating the values `±1` of a diagonal entry by the sign of its real part. So the
  identity component is `{1}`, which lies in `Z(Ĝ)`. In Kottwitz's terms, `W` acts on
  `Ĥ = T̂` through `W/W₀` by inversion, and the invariants are finite. This is the dual
  side of the endoscopic group `U(1) × U(1)`.
- `datum_no_section hopen hτ hτ2`: if moreover `τ * τ = 1`, there is no homomorphism
  `c : W →* GL₄(ℂ) × W` with values in `𝓗` and `(c w).2 = w`. The value `c τ` would be some
  `(t X, τ)` with `t ∈ T̂`, and `(t X)² = t · X t X⁻¹ · X² = X² = ρ(-1) ≠ 1`
  (`sq_of_mul_xElt_inv_mem`) contradicts `c τ * c τ = c (τ * τ) = 1`.
- `lhSubgroup W₀ hW₀` is `ᴸH = twisted T̂ liftQ _ = {(t Q^{ε(w)}, w) | t ∈ T̂}`, with
  `liftQ = coset … Q`. Its preimage over `1` is the connected group `T̂`
  (`isConnected_lhSubgroup`, `mem_lhSubgroup_one`). It has the section
  `w ↦ (Q^{ε(w)}, w)` (`lhSubgroup_section`). For every `x ∈ 𝓗`, `lhSubgroup_outer`
  gives `g` with `(g, x.2) ∈ ᴸH` and `h ∈ T̂` such that conjugation by `x.1` and by `g h`
  agree on `T̂`. Over `W₀` it takes `g = 1` and `h = x.1`. Off `W₀`, writing `x.1 = t X`, it
  takes `g = t Q` and `h = 1`.
- `isLocallyTrivialAt_one`: the constant cocycle `1` satisfies `IsLocallyTrivialAt` for every
  homomorphism into `W`, with `z = 1`.
- `exists_galois_nonsplit` covers `W = Gal(F̄/F)` for a number field `F`. Take an open
  subgroup `W₀` of index two whose complement contains an element `τ` of order two. Then there
  is a `GaloisEllipticDatum F (lgroup W₀ hW₀)` whose extension has no homomorphic section.
  There is also a subgroup `G` of `GL₄(ℂ) × Γ`, connected over `1`, with the following
  properties: the dual group of the matrix L-group `⟨(lgroup W₀ hW₀).n, G, hG⟩` (with
  `(lgroup W₀ hW₀).n = 2 + 2`) equals the datum's `Ĥ`, `G` has a section, and
  for each `x ∈ 𝓗` there are `g` over `x.2` in `G` and `h ∈ Ĥ` with `ad(x.1) = ad(g h)` on
  `Ĥ`. These are the conditions that the fields `galoisGroup`, `connected`, `dual_eq` and
  `outer` of `GaloisEllipticTriple` impose. The theorem gives no group scheme `H` and no
  `DualModel`, so it does not construct a `GaloisEllipticTriple`.

The hypotheses on `W₀` and `τ` hold for `F = ℚ`, `W₀ = Gal(ℚ̄/K)` with `K` an imaginary
quadratic field, and `τ` a complex conjugation.
