# The star map of Kazhdan and Patterson

The local metaplectic correspondence of Flicker and Kazhdan relates genuine representations of an
`n`-fold cover `G̃` of `G = GL_r(F)` to representations of `G` by an identity between their
characters. The characters of `G̃` are evaluated at `g*`, the image of `g ∈ G` under the star map of
Kazhdan and Patterson. This module defines that map. With `s(g)` a lift of `g` to `G̃`,

- `g* = s(g)ⁿ` for odd `n`;
- `g* = u(g) s(g)ⁿ` for even `n`, on the open set `G₀ = {g : R(g) ≠ 0}`.

Here `R(g) = ∏_{i<j} (x_i + x_j)` for the eigenvalues `x₁, …, x_r` of `g`, and `u(g) = ±1` is the
sign of Kazhdan and Patterson (1986), Theorem 2.1. The module works over a nonarchimedean local
field `F`. The cover is the extension of an arbitrary central cocycle `σ` on `GL_r(F)` with values
in `μ_n(F)` (`rootsOfUnity n F`), for example the Kazhdan–Patterson cocycles of the Library.

## The `n`-th power of a lift

`kpNthPowerLift σ n g` is `s(g)ⁿ`, the `n`-th power of the distinguished lift `sectionMap σ g`. Two
lifts of `g` differ by a central coefficient `ζ`, and `ζⁿ = 1`. So `s(g)ⁿ` is the `n`-th power of
every lift of `g`. This is `pow_eq_kpNthPowerLift`: if every coefficient `a` satisfies `aⁿ = 1`,
then `xⁿ = kpNthPowerLift σ n (projection σ x)` for every `x` in the cover. It is the remark of
Kazhdan and Patterson (1986), §4, p. 200, that `t₀(g) = s(g)ⁿ` does not depend on the section.

## The polynomial `R`

Let `KPIndexPair r` be the set of pairs `(k, l)` with `k < l`. The matrices `E_{kl} - E_{lk}`,
`(k, l) ∈ KPIndexPair r`, form a basis of the skew-symmetric `r × r` matrices. The map
`X ↦ gX + Xgᵀ` preserves skew-symmetry. `kpSkewDerivationMatrix g` is its matrix in this basis.
The entry at `((i, j), (k, l))` is the `(i, j)` entry of `g(E_{kl} - E_{lk}) + (E_{kl} - E_{lk})gᵀ`:

`g_{ik}[l = j] - g_{il}[k = j] + [i = k] g_{jl} - [i = l] g_{jk}`.

`kpRootSumDiscriminant g` is the determinant of this matrix. For a diagonal matrix `diag(d)` the
matrix is diagonal with entries `d_i + d_j`, so `R(diag(d)) = ∏_{i<j} (d_i + d_j)`. This is
`kpRootSumDiscriminant_diagonal`.

This is the polynomial `R = ∏_{i<j} (x_i + x_j)` of Kazhdan and Patterson (1986), §2, p. 180,
written in the coefficients of the characteristic polynomial. Conjugating `g` by `h` corresponds to
the change of variables `X ↦ hXhᵀ`, so the determinant depends only on the conjugacy class of `g`.
Over an algebraic closure, triangularize `g`. In a suitable order of the basis, the map is then
triangular with diagonal entries `x_i + x_j`. So `kpRootSumDiscriminant g = ∏_{i<j} (x_i + x_j)`
for every `g`. This module proves only the diagonal case.

## The sign `u`

Kazhdan and Patterson (1986), §2, pp. 180–181, construct an element `A` of `K₂` of the complement
of the divisors of `R` and of `σ_r` in the space of characteristic polynomials. They define
`u(g) = h₂(A(σ₁(g), …, σ_r(g)))` on `G₀`, with `h₂` the quadratic Hilbert symbol. Theorem 2.1 lists
its properties: (i) `u` is a continuous class function on `G₀`. (v) Let
`j : E₁ˣ × ⋯ × E_tˣ → G` be a maximal torus with `Σ_i [E_i : F] = r`, and let `x = (x₁, …, x_t)`
satisfy `R(j(x)) ≠ 0`. Then

`u(j(x)) = ∏_i (x_i, (-1)^r P_{j(x)}(-x_i) / 2x_i)_{2,E_i} · (-1, R(j(x)))_{2,F}`,

where `P_{j(x)}` is the characteristic polynomial of `j(x)`.

This module takes formula (v) as the definition on the regular semisimple elements. Let `g` be
regular semisimple, with characteristic polynomial `χ = P₁ ⋯ P_t`, a product of distinct monic
irreducible factors. Then `F[X]/(χ) ≅ ∏_i F[X]/(P_i)`, and `g` lies in the maximal torus
`∏_i (F[X]/(P_i))ˣ`, with `x_i` the class of `X` in `E_i = F[X]/(P_i)`. So (v) computes `u(g)`.

- `kpStarSignFactor r χ P` is the factor at `P`. For irreducible `P`, let `E = AdjoinRoot P` and
  let `x` be its root. Give `E` the structure of a nonarchimedean local field by the spectral norm
  (`LocalField.FiniteExtension.normedField`, `valuativeRel`, `isLocalField`). The factor is the
  quadratic Hilbert symbol `hilbertSymbol E x y` with `y = (-1)^r χ(-x) / (2x)`. If `P` is
  reducible, `x = 0` or `y = 0`, the factor is `1`.
- `kpStarSign g` is the product of `kpStarSignFactor r χ P` over the multiset
  `normalizedFactors χ` of monic irreducible factors of `χ`. It is multiplied by
  `hilbertSymbol F (-1) R(g)` if `R(g) ≠ 0`, and by `1` otherwise.

On the regular semisimple `g` with `R(g) ≠ 0` no default is used. The root `x_i` is nonzero
because `det g ≠ 0`. Over an algebraic closure, `χ(-x_i) = ∏_k (-x_i - x_k)`, and the factor
`k = i` is `-2x_i`. So `y = ∏_{k≠i} (x_i + x_k)`, a product of factors of `R(g)`, hence nonzero.
On other elements the value of `kpStarSign` carries no meaning. This module does not construct the
element `A` of `K₂`, and does not prove that `kpStarSign` agrees with `u`. It also does not prove
the properties (i)–(iv) of Theorem 2.1.

The Library's `hilbertSymbol` is the quadratic Hilbert symbol of a nonarchimedean local field with
`2 ≠ 0`. It is `1` when the first entry is a square and the quadratic norm residue character of
`F(√a)/F` otherwise. It is symmetric (`hilbertSymbol_comm`) and takes values `±1`, so the order of
the entries and the choice between the symbol and its inverse do not matter.

## The star map

`kpSignRootOfUnity hn : ℤˣ →* rootsOfUnity n F`, for even `n`, sends `±1` to `±1 ∈ μ_n(F)`.

`kpStarMap hn σ g` is defined for `hn : (n : F) ≠ 0`.

- For odd `n`, it is `kpNthPowerLift σ n g`.
- For even `n`, it is `inl σ (kpSignRootOfUnity (kpStarSign g)) * kpNthPowerLift σ n g`. Here
  `inl σ` is the inclusion of the coefficients. The hypothesis `hn` gives `2 ≠ 0` in `F`, which
  `kpStarSign` needs.

This is the map `t` of Kazhdan and Patterson (1986), §4, p. 200: `t(g) = t₀(g)` for odd `n`, and
`t(g) = t₀(g) u(g)` on `G₀` for even `n`. It is also the map `x ↦ x*` of Flicker and Kazhdan
(1986), §4, p. 60. Since `u(g) = ±1` is central, the order of the factors does not matter. For
even `n` the value of `kpStarMap` has the intended meaning on the regular semisimple `g` with
`R(g) ≠ 0`. These include every `g` such that `gⁿ` is regular semisimple: then the `x_iⁿ` are
distinct, so `x_i + x_j ≠ 0` for `i ≠ j`.

Theorem 4.1 of Kazhdan and Patterson (1986) proves, for their covers, that `t` is equivariant for
conjugation, that `t(hx) = t(h) t(x)` for split `h` commuting with `x`, and that `t(h) = s(hⁿ)` on
the diagonal torus. This module does not state these properties.

## Sources and provenance

- D. A. Kazhdan and S. J. Patterson, *Towards a generalized Shimura correspondence*, Adv. Math. 60
  (1986), no. 2, 161–234. Source `kazhdan-patterson-1986-generalized-shimura`. PDF page = printed
  page − 160. §2, printed p. 180 (PDF p. 20): `R = ∏_{i<j}(x_i + x_j)`. Printed pp. 180–181 (PDF
  pp. 20–21): the element `A`, the open set `G₀`, the definition of `u` by the quadratic Hilbert
  symbol. Printed pp. 181–182 (PDF pp. 21–22): Theorem 2.1, with formula (v), checked on the page
  image of PDF p. 22. §4, printed p. 200 (PDF p. 40): `t₀(g) = s(g)ⁿ`, its independence of the
  section, the definition of `t`, and Theorem 4.1.
- Y. Z. Flicker and D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS 64 (1986),
  53–110. Source `flicker-kazhdan-1986-metaplectic-correspondence`. §4, printed p. 60 (PDF p. 8): the
  definition of `x*`, with the same formula for `u` on elliptic elements and
  `R(x) = ∏_{i<j}(x_i + x_j)`.
- Y. Z. Flicker, *On the symmetric square. Unit elements*, Pacific J. Math. 175 (1996), no. 2,
  507–526, Appendix *On the transfer sign of endo-lifting*, from printed p. 520. Source
  `flicker-1996-symmetric-square-unit-elements`. It recalls the map `t` and the sign `u` on `G₀`.
  It corrects Corollary 2.2 of Kazhdan and Patterson (1986) and the sign in statements of both papers on
  the transfer of orbital integrals. It leaves Theorem 2.1 and the definition of `t`
  unchanged.
