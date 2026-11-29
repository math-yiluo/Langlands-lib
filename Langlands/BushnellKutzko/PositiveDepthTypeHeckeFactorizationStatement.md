# Factorization of the intertwining double cosets of a simple type of kind (a)

`Langlands.BushnellKutzko.PositiveDepthTypeHeckeFactorizationStatement` concerns a smooth
complex representation `ρ` of a subgroup `J` of `GL_n(F)`, where `F` is a nonarchimedean local
field and `n > 0`. The kind-(a) hypothesis is
`IsSimpleTypeData ψF S q e (glRepresentationToAut ρ)`, with additive character `ψF`, stratum
`S`, defining-sequence choice `q` and period `e`. The field and the representation carrier
have independent universes. Write `I_G(ρ)` for `representationSelfIntertwining ρ.representation`
and use `B_β^× = centralizerUnitGroup S.b` for the centralizer unit group in the `toLin` model.

For each `y ∈ I_G(ρ)` with `toLin y ∈ B_β^×`, the proposition gives `p ∈ GL_n(F)` and a list
`l = [s₁, …, s_k]` in `GL_n(F)` satisfying these conditions.

- `toLin p ∈ B_β^×`, `p J p⁻¹ = J`, and `p ∈ I_G(ρ)`.
- Each `s ∈ l` satisfies `toLin s ∈ B_β^×`, `s * s = 1`, and `s ∈ I_G(ρ)`.
  Also `J s J s J ∩ I_G(ρ) ⊆ J ∪ J s J`.
- `y ∈ J (p * l.prod) J`.
- For `j < k`, `J (p * (l.take j).prod) J l[j] J ∩ I_G(ρ) ⊆ J (p * (l.take (j + 1)).prod) J`.
  The element `l[j]` in zero-based indexing is `s_{j+1}`.

All products of subsets here are pointwise products.

## Representatives and reduced words

Transport the pair along `toLin` and the isomorphism from `IsSimpleTypeData`. Write
`λ = κ ⊗ σ` for the simple type on `J = J(β, 𝔄)`, `E = F[β]`, `B = End_E(V)` and
`𝔅 = 𝔄 ∩ B`. The orders `𝔄` and `𝔅` come from the same chain `(L_t)` of `𝔬_E`-lattices,
which has period `e` over `E`.

By (5.5.11), an intertwining element `y` lies in `J w J` with `w ∈ W̃(𝔅) = W₀(𝔅) ⋉ D(𝔅)`.
Here (5.5.8)–(5.5.9) give permutations of the equal-size `E`-blocks and independent powers
of a uniformizer `π_E` on those blocks. The decomposition on printed p. 184 and the
rank-`e` Iwahori identification (5.5.14) give `w = Π^a s_{i₁} ⋯ s_{i_k}` with `k = ℓ(w)`
and `Π = Π(𝔅)` of length zero. For `e > 1` the simple generators before (5.6.10) are the
finite adjacent block swaps `s₁, …, s_{e−1}` and `s₀ = Π s₁ Π⁻¹`. For `e = 1` the list is
empty. Choose `p = Π^a` and `l = [s_{i₁}, …, s_{i_k}]`. By (5.6.7), `Π` normalizes `J` and
has an invertible intertwiner. Iteration and inversion give these properties for `p`.
The simple generators square to one by construction and intertwine `λ` by (5.6.10).
The normalizer property used in (5.6.9) allows the length-zero factor to be prepended to
every prefix double coset. Each prefix `v` and the following generator `s` satisfy
`ℓ(v s) = ℓ(v) + 1`.

## The two support inclusions

BK93 proves convolution support in (5.6.11) by passing to the auxiliary type of (5.5.13).
The length-additive double-coset equality (5.6.12)–(5.6.14) there concerns `U(𝔅)`.
The source also derives the rank-one quadratic relation through (5.6.5) and (5.4.6)(ii).
The two set inclusions for `J` in this proposition are additional formulations, derived
below from the group and order data.

**Products along the word.** Put `P = rad(𝔄)`, `M = 𝔐(𝔅)^×` and `H = U(𝔅) U¹(𝔄)`.
The group `J = U(𝔅) J¹(β, 𝔄)` lies in `H` because `J¹(β, 𝔄) ⊆ U¹(𝔄)`.
The quotient `U(𝔅)/U¹(𝔅)` is covered by `M` and `U¹(𝔅) ⊆ U¹(𝔄)`, so
`H = M (1 + P) = M + P` as sets. The last equality uses `m P = P` for `m ∈ M`.

Number the blocks by their drop order `i = 0, …, e−1`. In block `i`, the component of
`L_t` is `π_E^⌈(t−i)/e⌉ L`, with `L = 𝔬_E^f` in the chosen block basis. Let `Λ_b` be the
lattice of `F`-linear block maps carrying `π_E^q L` into `π_E^(q+b) L` for all integers
`q`. Thus `π_E^a Λ_b π_E^(−a') = Λ_(b+a−a')`. The block `(i,j)` of `P` is
`Λ_⌈(j−i+1)/e⌉`. Indeed, `P L_t ⊆ L_(t+1)` requires the maximum difference between the
target and source exponents as `t` varies. The maximum is attained at `t ≡ j (mod e)`.
On the diagonal the exponent is one. Off the diagonal it is `m_ij = ⌈(j−i)/e⌉`.

An element `w ∈ W̃(𝔅)` maps block `i` to `τ(i)` by `π_E^a_i`. In `w H w⁻¹`, the possible
diagonal blocks remain `GL_f(𝔬_E) + Λ_1`. The off-diagonal block in position
`(τ(i), τ(j))` varies independently in `Λ_(m_ij+a_i−a_j)`. Additive Haar measure on
`End_F(V)` restricts to a left Haar measure on `H` because left multiplication by
`H ⊆ U(𝔄)` preserves the lattice `𝔄`. Taking the ratio of the volumes of `H` and
`H ∩ w H w⁻¹`, the diagonal volumes cancel. The result is `c^N`, where
`c = [Λ_0 : Λ_1]` and

`N = ∑_{i ≠ j} max(0, m_ij + a_i − a_j − m_(τ(i),τ(j)))`.

This calculation also applies to the rank-`e` Iwahori `U(𝔠)` of `GL(e,K)` in (5.5.14).
The blocks there are scalar, the same `m_ij` occur, and `c` becomes `|k_K|`. By the
Iwahori index formula (5.4.3)(ii), used in the proof of (5.6.12)–(5.6.14), the index
for that Iwahori is `|k_K|^ℓ(w)`. Hence `N = ℓ(w)` and `[H : H ∩ w H w⁻¹] = c^ℓ(w)`.

For a prefix `v` and its next generator `s`, the product `H v H s H` is a union of
at most `c^ℓ(v) c^ℓ(s)` left cosets of `H`, using the two left-coset decompositions.
It contains `H v s H`, whose left-coset count reaches this bound. Thus
`H v H s H = H v s H`. If `g ∈ J v J s J` intertwines `λ`, (5.3.2)(i) gives
`g = j b j'` with `j, j' ∈ J` and `b ∈ B^×`. Then `b ∈ H v s H`. Writing the exterior
`U(𝔅)` factors first and last, (1.6.1) contracts the middle product by
`U¹(𝔄) x U¹(𝔄) ∩ B^× = U¹(𝔅) x U¹(𝔅)` for `x = v s ∈ B^×`. This gives
`b ∈ U(𝔅) v s U(𝔅)` and therefore `g ∈ J v s J`.

**Squares of the generators.** For a finite generator `s = s_i` with `i ≥ 1`, remove
the lattice between the two consecutive drops of the swapped blocks and its `π_E`-translates.
The resulting subchain includes `L₀`. The common stabilizer of those lattices contains `s` and
`J ⊆ U(𝔄)`. For any `g ∈ J s J s J` intertwining `λ`, use (5.5.11) to write `g ∈ J w J`
with `w ∈ W̃(𝔅)`. Thus `w` fixes each lattice of this subchain. Fixing `L₀` forces the
powers of `π_E` in `w` to be zero. The remaining cuts in `L₀/π_E L₀` force the block
permutation to preserve each singleton block and the pair of swapped blocks. Consequently
`w = 1` or `w = s`. Conjugation by `Π` preserves `J` and the intertwining set by (5.6.7),
so the same argument gives the inclusion for `s₀`.

## Source

C. J. Bushnell and P. C. Kutzko, *The admissible dual of GL(N) via compact open subgroups*
(1993), `bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.
See (1.1.2) and the radical description, printed pp. 20–21, (1.2.1)–(1.2.4), printed
pp. 24–25, (1.6.1), printed p. 47, (3.1.8) and (3.1.14)–(3.1.15), printed pp. 90 and 95,
(5.3.2)(i), printed pp. 176–177, and (5.4.3)(ii) and (5.4.6)(ii), printed pp. 178–179.
For the block arrangement and representatives see (5.5.1)–(5.5.3), printed pp. 181–182,
(5.5.8)–(5.5.11), printed pp. 183–185, and (5.5.13)–(5.5.14), printed pp. 185–186.
The convolution argument and generators are in (5.6.5), printed pp. 189–190, and
(5.6.7)–(5.6.14), printed pp. 190–193. PDF page = printed page + 12.
