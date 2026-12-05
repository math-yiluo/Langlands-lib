# Existence of principal-series parameters for spherical representations

The module `Langlands.Shimura.Unitary.KottwitzSphericalParameterStatement` states one
proposition, `Langlands.Shimura.KottwitzUnramified.SphericalParameterExistenceStatement`, and
proves nothing.

## Setting

`K` is a CM field with totally real subfield `E`, `A` is a `K`-algebra that is
finite-dimensional over `ℚ`, `σ : SecondKindInvolution E K A` is an involution of the second
kind and `n` is a natural number. `LocalPoints σ p` is the group `G(ℚ_p)` of points of the
similitude group of `(A, σ)` over the completion `ℚ_p` of `ℚ` at a finite place `p`. An
unramified chart `c : UnramifiedChart σ p n` (module `KottwitzChart`) identifies `K_w ⊗_K A`
with `M_n(K_w)` at every place `w` of `K` above `p` and puts the transported involution in the
standard antidiagonal form. It defines the level `c.level`, the points whose matrix
coordinates lie in `Π_w GL_n(O_w)`. The module `KottwitzPrincipalSeries` defines the upper
triangular Borel subgroup `c.borel`, the diagonal torus `c.torus` and the projection
`c.torusProjection : c.borel →* c.torus`.

The module `KottwitzPrincipalSeries` also defines:

- `UnramifiedChart.IsSphericalIrreducible Ω π`, for a smooth representation `π` of `G(ℚ_p)`
  over a field `L` and a field `Ω` with `[Algebra L Ω]`: `K` is unramified at `p`
  (`IsUnramifiedAt p K`), the scalar extension `Ω ⊗_L π` (`scalarExtension Ω`) is
  irreducible, and `π` has a nonzero vector fixed by `c.level`.
- `UnramifiedChart.HasPrincipalSeriesParameter π ξ`, for a character `ξ : c.torus →* Ωˣ`:
  `c.IsSphericalIrreducible Ω π` holds, `ξ` is unramified (`IsUnramifiedCharacter`: trivial on
  the torus points in `c.level`), and `Ω ⊗_L π` is a subquotient (`IsSubquotientOf`: some
  subrepresentation maps onto it by an intertwining map) of the unnormalized principal series
  `c.principalSeries ξ`. This is the smooth induction from `c.borel` of the line on which
  `b ∈ c.borel` acts by `ξ(c.torusProjection b)`, that is, the smooth functions `f` on
  `G(ℚ_p)` with values in `Ω` and `f(b g) = ξ(b) f(g)`.

`π.IsAdmissible` is the Library's admissibility of a smooth representation: `π` is smooth and
its space of vectors fixed by any open subgroup is a finitely generated, hence
finite-dimensional, `L`-vector space.

## Statement

`SphericalParameterExistenceStatement.{u, v, w, uL, uV, uΩ} σ n`: if `0 < n`, then for every
finite place `p : HeightOneSpectrum (𝓞 ℚ)`, every unramified chart `c : UnramifiedChart σ p n`,
every field `L : Type uL`, every algebraically closed field `Ω : Type uΩ` of characteristic
zero with an `L`-algebra structure, and every smooth representation
`π : SmoothRep.{uL, w, uV} L (LocalPoints σ p)` that is admissible (`π.IsAdmissible`) and
satisfies `c.IsSphericalIrreducible Ω π`, there is a character `ξ : c.torus →* Ωˣ` with
`c.HasPrincipalSeriesParameter π ξ`.

The universe parameters are those of `E`, `K`, `A`, `L`, the carrier of `π` and `Ω`. The
arguments `σ` and `n` are explicit; `E`, `K`, `A` and their instances are implicit. No
hypothesis is made beyond `0 < n`, admissibility and `c.IsSphericalIrreducible Ω π`: there is
no condition on the cardinality of `Ω`, and `L` need not embed in `ℂ`. Since `Ω` has
characteristic zero and `L → Ω` is injective, `L` has characteristic zero.

The hypothesis `0 < n` matches `KottwitzLocal.FramePolynomialExistenceStatement` (module
`KottwitzSphericalExistenceStatements`), whose Markdown explains that for `n = 0` the chart
level is the whole group `G(ℚ_p) ≅ ℚ_p^×`, which is not compact.

## Source

Cartier, *Representations of p-adic groups: a survey*, in *Automorphic Forms, Representations
and L-Functions*, Proc. Sympos. Pure Math. 33, part 1 (1979), pp. 111–155, source
`cartier-1979-representations-padic-groups` (in this range, printed page = PDF page − 1).
Cartier takes a connected reductive group `G` over a `p`-adic field, the centralizer `M` of a
maximal split torus `A`, a minimal parabolic subgroup `P = M N`, and the stabilizer `K` of a
special vertex of the building, "a special, good, maximal compact subgroup" (§3.5, printed
p. 140). The results used are:

- §3.3, Definition 3.1 (printed p. 136): for an unramified character `χ` of `M`, the
  unramified principal series `I(χ)` is the space of locally constant functions `f` on `G`
  with `f(m n g) = δ(m)^{1/2} χ(m) f(g)`, where `δ(m) = |det Ad_n(m)|`, with `G` acting by
  right translations.
- §4.2, Theorem 4.1 (printed p. 147): the Satake transform is an isomorphism of the spherical
  Hecke algebra `H(G, K)` onto the Weyl-group invariants `C[Λ]^W`; Corollary 4.2 (printed
  p. 149): every unital homomorphism `H(G, K) → C` is `ω_χ` for an unramified character `χ`
  of `M`.
- §4.3, Theorem 4.2 (printed p. 150): the spherical functions with respect to `K` are the
  functions `Γ_χ`, and `ω_χ(f) = ∫ Γ_χ f`.
- §4.4, Definition 4.2 (printed p. 150): a representation is spherical if it is smooth,
  irreducible and has a nonzero `K`-fixed vector. Theorem 4.3 (printed p. 151): a spherical
  representation is isomorphic to the representation `V_Γ` of a unique spherical function
  `Γ`; in the proof, its `K`-fixed vectors form a simple module over the commutative algebra
  `H(G, K)`, which is one-dimensional, and `H(G, K)` acts on this line by a character `ω`.
- §4.4, property (d) of the spherical principal series (printed p. 152): `I(χ)` has exactly
  one spherical Jordan–Hölder constituent, and it is isomorphic to `π_χ = V_{Γ_χ}`.

Together these give the classical statement: if `π` is spherical, its Hecke character `ω`
is `ω_χ` for some unramified `χ` (Corollary 4.2), its spherical function is `Γ_χ`
(Theorem 4.2), so `π ≅ π_χ` (Theorem 4.3), which is a Jordan–Hölder constituent, hence a
subquotient, of `I(χ)` (property (d)).

## Relation to Cartier's statement

- *The group, the level and the torus.* The hypothesis `IsUnramifiedAt p K`, contained in
  `c.IsSphericalIrreducible Ω π`, makes `c.level` a hyperspecial subgroup of `G(ℚ_p)`: the
  Markdown of the module `KottwitzChart` (section "Agreement with the general notions")
  explains that `c.level` is then the group of integral points of a reductive model over
  `ℤ_p` (Tits §3.8.1). A hyperspecial subgroup is the maximal compact subgroup attached to a
  hyperspecial, in particular special, vertex of the building, so `c.level` is a subgroup of
  the kind Cartier denotes `K`. The involution of a chart preserves the upper triangular matrices, so `G` is
  quasi-split over `ℚ_p` with Borel subgroup `c.borel`. In a quasi-split group the
  centralizer of a maximal split torus is the Levi factor of a Borel subgroup, here the
  diagonal torus `c.torus`, which therefore plays the role of Cartier's `M`, with
  `N` the kernel of `c.torusProjection`. An unramified character of `M` in Cartier's sense
  (§3.2, printed p. 134) is trivial on the kernel `⁰M` of `ord_M`, which is the largest
  compact subgroup of `M` (printed p. 135) and equals `M ∩ K` (printed p. 140); for the
  torus this is `IsUnramifiedCharacter`, triviality on the torus points in `c.level`.
- *Normalization.* Cartier's `I(χ)` is normalized by `δ^{1/2}`, while
  `c.principalSeries ξ` is unnormalized, so `I(χ)` is `c.principalSeries (χ δ^{1/2})` and the
  parameter `ξ` corresponds to Cartier's `χ δ^{1/2}`. The modulus character `δ` of the
  unramified torus takes values in the powers of `p`, and a square root of `p` exists in the
  algebraically closed field `Ω`, so `χ = ξ δ^{-1/2}` is an unramified character with values
  in `Ωˣ`. The representation `I(χ)` depends only on `ξ = χ δ^{1/2}`, so the choice of the
  square root of `p` used to define `δ^{1/2}` does not matter.
- *Coefficients.* Cartier works over `ℂ`. The representation here is `Ω ⊗_L π`, over an
  algebraically closed field `Ω` of characteristic zero. It is irreducible by hypothesis, and
  it has a nonzero `c.level`-fixed vector because the fixed vectors of a scalar extension
  are the scalar extension of the fixed vectors. Cartier's arguments for Theorems 4.1–4.3
  and property (d) use of `ℂ` that it has characteristic zero (the idempotent of a compact
  open subgroup and the Haar integrals of locally constant functions with compact support
  are finite sums with rational coefficients), that it contains a square root of `p` (for
  `δ^{1/2}`) and that it is algebraically closed (for the characters of `C[Λ]^W` in
  Corollary 4.2); all three hold for `Ω`. In the proof of Theorem 4.3, Cartier deduces that
  the simple `H(G, K)`-module of `K`-fixed vectors is a line from the countable dimension of
  `H(G, K)` over `ℂ`, or from Hilbert's Nullstellensatz. Over `Ω` the admissibility of `π`
  gives this directly: the `K`-fixed vectors of `Ω ⊗_L π` are `Ω ⊗_L π^K`, a
  finite-dimensional `Ω`-vector space and a simple module over the commutative algebra
  `H(G, K)`, hence a line, because `Ω` is algebraically closed. The commutativity of the
  Hecke algebra of a chart level, over every commutative ring, is the theorem
  `unramifiedChartHeckeCommutative` (module `UnramifiedChartHeckeProof`). The admissibility
  hypothesis is also a hypothesis of `KottwitzLocal.FramePolynomialExistenceStatement`.
