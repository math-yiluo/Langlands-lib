# Commutativity of the Hecke algebra of a standard unramified chart level

The module `Langlands.Shimura.Unitary.UnramifiedChartHeckeStatement` (namespace
`Langlands.Shimura.KottwitzUnramified`) states, and does not prove, the following. Take
a place where the CM field is unramified. The level of a standard unramified chart of
the unitary similitude group at that place has a commutative Hecke algebra, over every
commutative ring.

## Statement

Let `σ : SecondKindInvolution E K A` be an involution of the second kind of the
algebra `A` over the CM extension `K / E`, and let `n : ℕ` be a size. Then
`UnramifiedChartHeckeCommutativeStatement σ n` is the proposition:

> for every place `p` of `ℚ` with `IsUnramifiedAt p K` (every place of `K` above `p` has
> ramification index `1` over `ℚ`), every standard unramified chart
> `c : UnramifiedChart σ p n`, every commutative ring `R : Type t` and all
> `a b : LevelHecke.LevelHeckeAlgebra R c.level`, we have `a * b = b * a`.

The fields `E`, `K`, the algebra `A` and the ring `R` lie in arbitrary universes `u`,
`v`, `w`, `t`. Neither finiteness nor simplicity of `A` is assumed. A chart is an
isomorphism `K_w ⊗_K A ≃ M_n(K_w)`, so the existence of one forces `dim_K A = n²`.

The size `n = 0` is admitted, and there the statement holds for a trivial reason. A
chart of size `0` forces `A = 0`. Then the underlying unit of a point is unique, and the
multiplier identifies `G(ℚ_p)` with `ℚ_pˣ`. The integrality conditions that define
`c.level` concern matrix entries, and there are none, so `c.level` is all of
`G(ℚ_p)`. This level is not compact. The coset space `G/L` is a single point, so
`LevelHecke.LevelHeckeAlgebra R L` is `R` with its own product, by the convolution
formula for a single coset. The hyperspecial description and the Cartan argument below
concern only `n > 0`.

Here `G = G(ℚ_p) = LocalPoints σ p` consists of the pairs `(g, μ)` with
`g ∈ (ℚ_p ⊗_ℚ A)ˣ`, `μ ∈ ℚ_pˣ` and `g σ(g) = μ`. The level `L = c.level` is the
subgroup of points whose chart coordinates lie in `Π_{w ∣ p} GL_n(O_w)`. The algebra
`LevelHecke.LevelHeckeAlgebra R L` (module `Langlands.Shimura.LevelHeckeAlgebra`) is
`R[G/L]^L`: the `L`-invariant, finitely supported `R`-valued functions on the left
cosets `G/L`. Its product is the convolution `heckeMul`, and its unit is the indicator
of the coset `L`. It acts on the `L`-fixed vectors of every representation of `G` over
`R`.

## Sources

The `L`-bi-invariant functions are commutative under convolution when `L` is a special
maximal compact subgroup of a reductive group over a local field. Two sources state
this, both over `ℂ`:

- Tits, *Reductive groups over local fields*, Proc. Sympos. Pure Math. 33, part 1
  (1979), §3.3.3, printed p. 51 (PDF p. 55), source
  `tits-1979-reductive-groups-local-fields`. This gives the Cartan decomposition
  `G(K) = G(K)_0 Z(K) G(K)_0` for the stabilizer `G(K)_0` of a special point, where
  `Z` is the centralizer of a maximal split torus. It adds that the Hecke algebra of
  `G(K)_0` is commutative.
- Cartier, *Representations of p-adic groups: a survey*, same volume, §4.2, printed
  pp. 147–148 (PDF pp. 148–149), source `cartier-1979-representations-padic-groups`.
  Theorem 4.1 is Satake's isomorphism, and Corollary 4.1 says that `ℋ(G, K)` is
  commutative, for the special maximal compact subgroup `K` of §3.

For `n > 0`, the chart level is hyperspecial, and in particular special, at a place
where `K` is unramified. This step is derived and not stated in the sources.

- In chart coordinates a point `(g, μ)` satisfies `g θ(g) = μ`, a scalar matrix. If the
  coordinates of `g` and `g⁻¹` are integral, then so are those of `θ(g)` and `θ(g⁻¹)`,
  because the maps `c_w` preserve integers. A diagonal entry of the scalar matrix then
  shows that `μ` and `μ⁻¹` are integral. This needs `n > 0`.
- So `L` is the group of integral points of the group scheme over `ℤ_p` defined by the
  integral chart equations, with multiplier in `ℤ_pˣ`. This is the unitary similitude
  group scheme of the unimodular Hermitian lattice `Π_w O_wⁿ`. It is reductive over
  `ℤ_p` when `K` is unramified at `p`.
- Tits §3.8.1 (printed p. 55, PDF p. 59) then makes `L` hyperspecial.

The page `KottwitzChart.md` gives this argument.

The statement over an arbitrary commutative ring is also derived. Every element of
`R[G/L]^L` is a finite `R`-combination of indicators of double cosets `LgL` with
finitely many left cosets, and the structure constants are counts of cosets. The
argument below works with these counts directly, over every `R`.

Gross, *On the Satake isomorphism* (1998), Proposition 2.6 (PDF p. 4), source
`gross-1998-satake-isomorphism`, gives the Cartan decomposition for split groups. For
`GL_n` it is the theory of elementary divisors, which is used at the split places
below.

## Expected argument

This sketch is not formalized here. For `n = 0` the algebra is `R`, as explained
above. For `n > 0` it is Gelfand's argument with the transpose in chart coordinates.

1. **The anti-automorphism.** Write `θ` for the transported involution,
   `θ(x)_w = J · c_w(x_{w̄})ᵀ · J`. Let `(g, μ)` be a point, so `g θ(g) = μ`. Then also
   `θ(g) g = μ`, and transposing at every place gives `θ(gᵀ) gᵀ = μ`. So
   `ι(g, μ) = (gᵀ, μ)`, with the transpose taken at every place `w ∣ p`, is an
   anti-automorphism of `G` that preserves `L`.
2. **Cartan decomposition.** Every point lies in `L t L` with `t` diagonal in chart
   coordinates.
   - At a pair of places `w ≠ w̄`, the `w`-coordinate determines the point, and Smith
     normal form over `O_w` applies.
   - At a place `w = w̄`, the place `v` of `E` is inert and `K_w / E_v` is unramified.
     Use the Cartan decomposition of the unitary similitude group of the form of `J`
     with respect to its hyperspecial subgroup (Tits §3.3.3).
   - The multiplier `μ ∈ ℚ_pˣ` is common to all places. Choose the factors from `L`
     with multiplier `1`. At `w = w̄` this is possible because the norm
     `O_{K_w}ˣ → O_{E_v}ˣ` is onto for an unramified extension: a central unit adjusts
     the multiplier.

   Hence `ι(L g L) = L ι(g) L = L g L` for every `g`, since `tᵀ = t`.
3. **Commutativity.** The map `f ↦ f ∘ ι` sends `L`-bi-invariant functions to
   `L`-bi-invariant functions, and it fixes each double coset. So it fixes every
   element of the Hecke algebra. It is also anti-multiplicative. The two counts of
   cosets that appear agree, because `ι` exchanges the left and right cosets inside
   each double coset. Hence the algebra is commutative.
