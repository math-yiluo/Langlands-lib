# Hecke characters of the chart level come from unramified principal series

The module `Langlands.Shimura.Unitary.KottwitzSatakeCharacterStatement` states one
proposition, `Langlands.Shimura.KottwitzUnramified.SphericalHeckeCharacterRealizationStatement`,
and proves nothing.

## Setting

`K` is a CM field with totally real subfield `E`, `A` is a `K`-algebra that is
finite-dimensional over `ℚ`, `σ : SecondKindInvolution E K A` is an involution of the second
kind and `n` is a natural number. `LocalPoints σ p` is the group `G(ℚ_p)` of points of the
similitude group of `(A, σ)` over the completion `ℚ_p` of `ℚ` at a finite place `p`. An
unramified chart `c : UnramifiedChart σ p n` (module `KottwitzChart`) identifies `K_w ⊗_K A`
with `M_n(K_w)` at every place `w` of `K` above `p` and puts the transported involution in the
standard antidiagonal form. Its level `c.level` is the subgroup of points whose matrix
coordinates, and those of their inverses, lie in `∏_{w ∣ p} M_n(O_w)`. The module
`KottwitzPrincipalSeries` defines the upper triangular Borel subgroup `c.borel`, the diagonal
torus `c.torus`, the projection `c.torusProjection : c.borel →* c.torus` (diagonal parts), and:

- `UnramifiedChart.IsUnramifiedCharacter ξ`, for `ξ : c.torus →* Ωˣ`: `ξ` is trivial on the
  torus points that lie in `c.level`.
- `UnramifiedChart.principalSeries ξ`, the unnormalized principal series: the smooth
  induction (`Induction.smoothInduced`) from `c.borel` of the line on which `b ∈ c.borel` acts
  by `ξ(c.torusProjection b)`, that is, the smooth functions `f : G(ℚ_p) → Ω` with
  `f(b g) = ξ(c.torusProjection b) f(g)`, with `G(ℚ_p)` acting by right translation.

The module `LevelHeckeAlgebra` defines, for a subgroup `J` of a group `G` and a commutative
ring `R`, the Hecke algebra `LevelHeckeAlgebra R J`: the `J`-invariant finitely supported
functions `a : G ⧸ J → R` on the left cosets, with the convolution product `heckeMul`,
`(a * b)(z J) = ∑_{y J} a(y J) b(y⁻¹ z J)`. It acts on the `J`-fixed vectors of every
representation `ρ` of `G` over `R` (`LevelHeckeAlgebra.instModuleFixedVectors`) by

`a • v = ∑_{x J} a(x J) ρ(x) v`

(`heckeAct`, `heckeAct_apply`). For a compact open `J`, identify `a` with the function
`g ↦ a(g J)` on `G`, which is bi-invariant under `J` and compactly supported. With the Haar
measure for which `J` has volume `1`, the product is the convolution of functions and the
action is `a • v = ∫_G a(g) ρ(g) v dg`, so `LevelHeckeAlgebra R J` is the spherical Hecke
algebra `H(G, J)` with coefficients in `R`. For `J = c.level` and `p` unramified in `K` this
algebra is commutative over every commutative ring (`unramifiedChartHeckeCommutative`, module
`UnramifiedChartHeckeProof`).

## Statement

`SphericalHeckeCharacterRealizationStatement.{u, v, w, uΩ} σ n`: if `0 < n`, then for every
finite place `p : HeightOneSpectrum (𝓞 ℚ)` with `IsUnramifiedAt p K`, every unramified chart
`c : UnramifiedChart σ p n`, every algebraically closed field `Ω : Type uΩ` of characteristic
zero and every `Ω`-algebra homomorphism `ω : LevelHeckeAlgebra Ω c.level →ₐ[Ω] Ω`, there are a
character `ξ : c.torus →* Ωˣ` with `c.IsUnramifiedCharacter ξ` and a nonzero `c.level`-fixed
vector `f` of `(c.principalSeries ξ).representation` such that `a • f = ω a • f` for every
`a : LevelHeckeAlgebra Ω c.level`.

The universe parameters are those of `E`, `K`, `A` and `Ω`; `σ` and `n` are explicit, and `E`,
`K`, `A` and their instances are implicit. There is no hypothesis on the cardinality of `Ω`.
The hypothesis `0 < n` is that of `KottwitzLocal.FramePolynomialExistenceStatement` (module
`KottwitzSphericalExistenceStatements`). An unramified chart with `n = 0` forces `A = 0`, and
its level is then the whole non-compact group `G(ℚ_p) ≅ ℚ_p^×`.

## Source

Cartier, *Representations of p-adic groups: a survey*, in *Automorphic Forms, Representations
and L-Functions*, Proc. Sympos. Pure Math. 33, part 1 (1979), pp. 111–155, source
`cartier-1979-representations-padic-groups` (in this range, printed page = PDF page − 1).
Cartier takes a connected reductive group `G` over a `p`-adic field, a maximal split torus `A`,
its centralizer `M`, a minimal parabolic subgroup `P = M N` (§3.2, printed p. 134) and a
special, good, maximal compact subgroup `K` (§3.5, printed p. 140). Haar measures are
normalized by `vol(K) = 1` (§4.1, printed p. 144).

- §4.2, Theorem 4.1 (printed p. 147): the Satake transform `S` is an algebra isomorphism of
  the spherical Hecke algebra `H(G, K)` onto `ℂ[Λ]^W`. Formula (28) (printed pp. 148–149):
  for an unramified character `χ` of `M`, `ω_χ(f) = ∫_M S f(m) χ(m) dm`. Corollary 4.2
  (printed p. 149): every unital homomorphism `H(G, K) → ℂ` is `ω_χ` for an unramified
  character `χ` of `M`.
- §4.3, formulas (33)–(35) (printed p. 150): `φ_{K,χ}(m n k) = χ(m) δ^{1/2}(m)` for `m ∈ M`,
  `n ∈ N`, `k ∈ K` (33); the spherical function `Γ_χ(g) = ∫_K φ_{K,χ}(k g) dk` (34); and
  `ω_χ(f) = ∫_G Γ_χ(g) f(g) dg` for `f ∈ H(G, K)` (35). The first step of Cartier's proof of
  (35) uses the left `K`-invariance of `f` to write this as `ω_χ(f) = ∫_G φ_{K,χ}(g) f(g) dg`.
- §3 (printed p. 144): the `K`-fixed vectors of the normalized principal series `I(χ)` are
  the constant multiples of `φ_{K,χ}`.

## Relation to Cartier's statement

- *The function `φ_{K,χ}` is the spherical vector.* The function `φ_{K,χ}` is right
  `K`-invariant and satisfies `φ_{K,χ}(b g) = (χ δ^{1/2})(b) φ_{K,χ}(g)` for `b ∈ P`, so it is a
  nonzero `K`-fixed vector of the unnormalized principal series with parameter
  `ξ = χ δ^{1/2}`. This `ξ` is unramified, because `δ` is trivial on the compact group
  `M ∩ K`. For `a` in the Hecke algebra, the value of `a • φ_{K,χ}` at `1` is
  `∑_{x K} a(x K) φ_{K,χ}(x) = ∫_G a(g) φ_{K,χ}(g) dg = ω_χ(a)` by formula (35) in the form
  above. The `K`-fixed vectors of the principal series form a line, spanned by `φ_{K,χ}`
  (by the Iwasawa decomposition `G = P K`, printed p. 140), and `a • φ_{K,χ}` is `K`-fixed, so
  `a • φ_{K,χ} = ω_χ(a) φ_{K,χ}`. Corollary 4.2 says that every character `ω` is an `ω_χ`;
  this is the proposition, with `f = φ_{K,χ}`.
- *The group, the level and the torus.* With `p` unramified in `K`, `c.level` is a
  hyperspecial subgroup of `G(ℚ_p)`: the Markdown of the module `KottwitzChart` (section
  "Agreement with the general notions") explains that it is then the group of integral points
  of a reductive model over `ℤ_p`. A hyperspecial subgroup is a special, good, maximal compact
  subgroup in Cartier's sense. The chart involution preserves the upper triangular and the
  diagonal matrices, so the upper triangular matrices form a Borel subgroup `B` of `G` defined
  over `ℚ_p`, with `B(ℚ_p) = c.borel`, and the diagonal matrices form a maximal torus `T` of `B`
  defined over `ℚ_p`, with `T(ℚ_p) = c.torus`; in particular `G` is quasi-split over `ℚ_p`.
  Let `S` be the maximal `ℚ_p`-split subtorus of `T`. Since `T` lies in the `ℚ_p`-Borel
  subgroup `B`, `S` is a maximal split torus of `G` and its centralizer is `T`: in
  characteristic zero the maximal tori of `B` defined over `ℚ_p` are conjugate under `B(ℚ_p)`,
  and one of them is the centralizer of a maximal split torus of `G` contained in `B`. So
  Cartier's `A` is `S` and Cartier's `M` is `T`, with `M = c.torus` on `ℚ_p`-points. (The
  group `S(ℚ_p)` is in general not the whole group of diagonal points with entries in `ℚ_p`,
  which can be disconnected, for example when `n` is odd and two places of `E` above `p` are
  inert in `K`.) An unramified character of `M` is trivial on the largest compact subgroup
  `°M` (§3.2, printed pp. 134–135), which is `M ∩ K` (printed p. 140); for `M = c.torus` and
  `K = c.level` this is `IsUnramifiedCharacter`.
- *Coefficients.* Cartier works over `ℂ`. Here `Ω` is any algebraically closed field of
  characteristic zero. Cartier's proof of Theorem 4.1 and Corollary 4.2 uses of `ℂ` that it has
  characteristic zero (the convolutions and Haar integrals of locally constant compactly
  supported functions are finite sums, with volumes that are positive rationals), that it
  contains a square root of the residue characteristic `p` (for `δ^{1/2}`, whose values are
  integral powers of `p^{1/2}`), and that it is algebraically closed (the characters of
  `ℂ[Λ]^W` come from points of the torus with character group `Λ`, by the integrality of
  `ℂ[Λ]` over `ℂ[Λ]^W`). All three hold for `Ω`.
- *Normalization.* Cartier's `χ` and the parameter `ξ` here are related by `ξ = χ δ^{1/2}`,
  because the Library's `principalSeries` is unnormalized.
