# The character relation of the metaplectic correspondence

`Langlands.Covering.KazhdanPatterson.KPCharacterLift` defines the identity between
Harish-Chandra characters through which Flicker and Kazhdan (1986), §26, and Zou (2023), §3.1,
define the local metaplectic correspondence. Here `F` is a nonarchimedean local field, `n ≥ 1`
with `n ≠ 0` in `F`, `G̃` is an `n`-fold cover of `G = GL_r(F)` with coefficients `μ_n(F)`, and
`ε : μ_n(F) → ℂˣ` is a fixed faithful character. Zou's relation (3.2) reads

```
Δ(xⁿ) · θ_π̃(x*) = (d_F(d_r) |n|_F^{r/2})⁻¹ · ∑_{t ∈ G, tⁿ = xⁿ} Δ(t) · θ_π(t) · ε(x*/t*)
```

for every `x ∈ G` with `xⁿ` regular semisimple. Here `π` is an irreducible representation of
`G`, `π̃` is a genuine irreducible representation of `G̃` (on which `μ_n(F)` acts through `ε`),
`θ` denotes Harish-Chandra characters, `x ↦ x*` is the star map `kpTwistedStarMap` (the map
`kpStarMap` of the module `MetaplecticStarMap`, corrected by a determinant factor on the twisted
cover; see below), and the other symbols are defined below. When it holds, Zou says that
`π̃` *lifts to* `π`, and that `π` is a *lift* of `π̃`.

The module treats the full group `GL_r(F)`, which is the case `β = (r)` of Zou's relation for a
standard Levi subgroup `G_β`.

## The quotient `x*/t*`

`projection_kpStarMap` proves that `x*` lies over `xⁿ`. Both cases of `kpStarMap` reduce to this:
for odd `n`, `x* = s(x)ⁿ`, and for even `n`, `x* = u(x) s(x)ⁿ` with a coefficient `u(x)`.

`kpStarLiftRatio hn σ x t` is the first coordinate of `x* (t*)⁻¹` in the cocycle extension. This is
the coefficient component in the model `μ_n(F) × GL_r(F)` of the extension. `inl_kpStarQuotient`
proves that when `tⁿ = xⁿ` the element `x* (t*)⁻¹` lies over `1`. In that case it is the image
`inl σ ζ` of `ζ = kpStarLiftRatio hn σ x t`, so `x* = ζ t*`. This `ζ` is the root of unity
`x*/t*` of (3.2). For other `t` the definition has no meaning, and the relation only uses it at
`t` with `tⁿ = xⁿ`.

## The star map of the twisted cover

Flicker and Kazhdan (§4, p. 60) define `x* = s(x)ⁿ` for odd `n` and `x* = u(x) s(x)ⁿ` for even
`n`, where `u` is "a class function which has the property that `x* = s(xⁿ)` for any diagonal
`x`", and they display the formula of Kazhdan–Patterson (1986), Theorem 2.1, for `u`. Zou (§3.1,
p. 9) takes `u` "exactly as in" Flicker–Kazhdan. Kazhdan–Patterson (1986), §4, define the same
map `t = t₀ u` on the cover `G̃^(c)` and state `t(h) = s(hⁿ)` for diagonal `h` (Theorem 4.1 (iii),
p. 201). The displayed `u` depends only on the characteristic polynomial, not on `c`. It realizes
the property on the untwisted cover: there `s₀(x)ⁿ = s₀(xⁿ) ∏_{i<j}(x_i, x_j)_n^{n(n−1)/2}` for
diagonal `x`, and for even `n` the formula gives `u(x) = ∏_{i<j}(x_i, x_j)₂`, the same sign.

On the cover with cocycle `σ = K · (det, det)^c`, `s(x)ⁿ = s(xⁿ) ∏_{0<k<n} σ(xᵏ, x)`, and the
determinant factor contributes `∏_{0<k<n} H(det xᵏ, det x)^c = H(d, d)^{c n(n−1)/2}` with
`d = det x`. This is `1` for odd `n`. For even `n` and `H` the Hilbert symbol or its inverse it is
the quadratic symbol `(d, −1)₂^c`, which need not be `1` when `c` is odd. Example: `F = ℚ₃`,
`n = 2`, `c = 1`, `r = 1`. The cover is given by the quadratic Hilbert symbol, `u = 1` in rank one,
and `s(3)² = (3, 3)₂ s(9) = −s(9)`. With the uncorrected star map, the relation would force every
lift `π̃` of the trivial character of `ℚ₃ˣ` to take the value `−1` at `s(9)`, while the
central-character condition `ω̃(s(zⁿ)) = ω(z)` of Zou's (3.1) asks for `ω̃(s(9)) = 1`.

The Library therefore uses the star map with the defining property of Flicker and Kazhdan:

- `kpDeterminantStarCorrection H c x = H(det x, det x)^{−c n(n−1)/2}`, an element of `μ_n(F)`;
- `kpTwistedStarMap hn K H c x = kpDeterminantStarCorrection H c x · kpStarMap hn σ x`, for the
  cocycle `σ = K · (det, det)^c`. With `K` the Kazhdan–Patterson cocycle `σ^(0)`, this gives
  `x* = s(xⁿ)` for diagonal `x`, by the two computations above;
- `projection_kpTwistedStarMap`: the corrected `x*` still lies over `xⁿ`;
- `kpTwistedStarLiftRatio hn K H c x t`, the first coordinate of `x* (t*)⁻¹` for the corrected
  map, which is the root of unity `x*/t*` when `tⁿ = xⁿ`, as for `kpStarLiftRatio`.

The correction is trivial when `n` is odd or `c` is even. It multiplies `x*` by a character of
`det x`, so the corrected map is still equivariant under conjugation, and it is compatible with
products over the blocks of a Levi subgroup, as in Zou's Lemma 3.5.

## The factor `Δ`

Zou defines, for `g` semisimple with eigenvalues `α_1, …, α_r` in an algebraic closure,

```
D(g) = ∏_{j<l, α_j ≠ α_l} |α_j − α_l|_F² / |α_j α_l|_F,     Δ(g) = D(g)^{1/2}.
```

`kpWeylDiscriminantFactor g` is `|weylDiscriminant g|_F^{1/2}`. Here `|·|_F` is the normalized
absolute value `LocalField.residueNormalizedAbsoluteValue F`, and
`Langlands.BaseChange.weylDiscriminant g` is the coefficient of `X^r` in the characteristic
polynomial of `Ad(g) − 1` on `M_r(F)` (Henniart–Lemaire's `D_G(g)`).

On regular semisimple `g` the two agree. `Ad(g)` has the eigenvalues `α_i/α_j` on `M_r`. So
`Ad(g) − 1` has the eigenvalue `0` exactly `r` times (for `i = j`), and the coefficient of `X^r`
is `∏_{i ≠ j}(1 − α_i/α_j)`. For each pair `i < j`,
`(1 − α_i/α_j)(1 − α_j/α_i) = −(α_i − α_j)²/(α_i α_j)`. Taking the absolute value, extended
multiplicatively to the splitting field, gives `D(g)`.

On semisimple `g` that are not regular the Library's discriminant is `0`, whereas Zou's `D`
omits the pairs of equal eigenvalues. The relation never meets such elements. Its left side has
`xⁿ`, which is regular semisimple by hypothesis. Its right side has elements `t` with
`tⁿ = xⁿ`, and these are regular semisimple: `t` commutes with `tⁿ = xⁿ`, so `t` lies in the
commutative étale algebra `F[xⁿ]`. Hence `t` is semisimple, and its eigenvalues are distinct
because their `n`-th powers are.

## The constant `d_F(d_r) |n|_F^{r/2}`

- `kpLocalDegreeFactor F m` is `d_F(m) = m · |m|_F^{-1/2}` for a natural number `m` (Zou, §2.2).
  When `m` is prime to the residue characteristic, `d_F(m) = m`. By Zou's Lemma 2.2, for `m ∣ n`
  (and `μ_n(F)` of order `n`), `[Fˣ : Fˣᵐ] = d_F(m)²`.
- `kpCenterDegree r n c` is `d_r = gcd(n, r − 1 + 2rc)`, Zou's `d_r` for the cover with twisting
  parameter `c` (Zou, §2.2). It depends only on `c` modulo `n`. The exponent `r − 1 + 2rc` is the
  one in the commutator formula `{g, (δ, …, δ)} = H(det g, δ)^{r − 1 + 2rc}` of the module
  `TorusMaximalIsotropic` (Kazhdan–Patterson 1984, proof of Proposition 0.3.1).
- `kpCharacterLiftConstant F r n c` is `d_F(d_r) · |n|_F^{r/2}`, the normalizing constant of
  (3.2). Since `d_r ∣ n` and `n ≠ 0` in `F`, `|d_r|_F` and `|n|_F` are positive.

## The relation

`IsKPCharacterLift hn K H c D ε π̃ π` is a property of a cocycle `K` of `GL_r(F)` with
coefficients `μ_n(F)`, a bilinear symbol `H`, an integer `c`, local splitting data `D` for the
cover `G̃` defined by the cocycle `K · (det, det)^c` (`K.pointwiseMul (determinantTwist H c)`),
the faithful character `ε`, a representation `π̃` of `G̃` and a representation `π` of `GL_r(F)`.
`G̃` carries the topology `D.topology`. The relation states:

1. `π̃` is irreducible, and every `ζ ∈ μ_n(F)` acts on it by the scalar `ε(ζ)`. Thus `π̃` is
   genuine with respect to `ε`, as in Zou's `Irr_ε(G̃)`.
2. `π` is irreducible.
3. Both are admissible (which in the Library includes smoothness). For every `x ∈ GL_r(F)` with
   `xⁿ` regular semisimple there are a value `a` of the character of `π̃` at
   `x* = kpTwistedStarMap hn K H c x` and values
   `b t` of the character of `π` at each `t` with `tⁿ = xⁿ`, in the sense of
   `Langlands.JacquetLanglands.HasCharacterValue`, such that
   `Δ(xⁿ) · a = (d_F(d_r) |n|_F^{r/2})⁻¹ · ∑_{tⁿ = xⁿ} Δ(t) · b t · ε(x*/t*)`, with
   `x*/t* = kpTwistedStarLiftRatio hn K H c x t`.

The character values are unique when they exist (`HasCharacterValue.unique`), so `a` is
`θ_π̃(x*)` and `b t` is `θ_π(t)`. By making the values exist, the relation also asserts that both
characters are given by locally constant functions near these points. This follows the pattern of
`Langlands.JacquetLanglands.IsJacquetLanglandsPair`.

The sum is a `finsum` over `{t | tⁿ = xⁿ}`. This set is finite. As shown above, each such `t` lies
in the commutative étale algebra `F[xⁿ]`, which is a finite product of fields, and `tⁿ = xⁿ` has
at most `n` solutions in each factor.

For even `n`, `kpStarMap`, and hence `kpTwistedStarMap`, has its intended meaning (`x* = u(x) s(x)ⁿ`) on the regular semisimple
`x` with `R(x) = ∏_{i<j}(x_i + x_j) ≠ 0`. Every `x` used here satisfies this. If `xⁿ` is regular
semisimple then the `x_i` are distinct, and `x_i = −x_j` with `i ≠ j` would give `x_iⁿ = x_jⁿ` for
even `n`. The same holds for each `t` with `tⁿ = xⁿ`.

Zou's cover is `σ^(c) = σ^(0) · (det, det)_n^c`. Here `σ^(0)` is the pullback, along
`g ↦ diag(det(g)⁻¹, g)`, of Matsumoto's cocycle of `SL_{r+1}(F)` for the Steinberg symbol
`(·,·)_n⁻¹`. So `σ^(c)` has the shape `K · (det, det)^c`, with `K = σ^(0)` and `H` the Hilbert
symbol `(·,·)_n`. The definition leaves `K` and `H` general. They enter the relation only through
the cover, its star map and its topology. The parameter `c` also enters through `d_r`. In the
Library's statements about Kazhdan–Patterson covers, for example
`KPMultisegmentClassificationStatement`, `K` is `steinbergKPCocycle (hc s) (ψ s) n hn hA H 0`, with
`H` the norm-residue pairing `KTheory.hilbertNormResiduePairing` or its inverse.

## What the relation does not include

- Zou's relation for a standard Levi subgroup `G_β` with more than one block, where `Δ` is the
  product of the block discriminants and `t` ranges over `G_β`.
- The central-character conditions of Flicker and Kazhdan. In their §26 the representations have
  central characters `ω̃` and `ω` with `ω̃(s(zⁿ)) = ω(z)`, and their relation sums over pairs
  `(t, z̃)`, with `t` modulo the centre of `GL_r(F)`, `z̃` central in `G̃` and `t* z̃ = x*`, with
  weights `ω̃(z̃)` (as recalled in Zou's Remark 3.1). Zou's Remark 3.1 drops the central-character
  restriction, and checks that his (3.2) agrees with their form when the condition holds.
- The statements about the relation: the correspondence between essentially square-integrable
  classes (the theorem of Flicker–Kazhdan, §26, and Zou's Proposition 3.6 and Definition 3.7).
  This file defines the relation and proves only `projection_kpStarMap`,
  `inl_kpStarQuotient` and `projection_kpTwistedStarMap`. It does not prove that
  `kpTwistedStarMap` equals `s(xⁿ)` on diagonal `x`; that is the computation explained above.

## Sources and provenance

- J. Zou, *Local metaplectic correspondence and applications*, Math. Z. 305 (2023), article 43,
  doi:10.1007/s00209-023-03368-6. Source `zou-2023-local-metaplectic-correspondence`. §2.2,
  "Page 7 of 33": the covers `σ^(c)`, the definition `d_F(m) = m · |m|_F^{-1/2}` and
  `d_r = gcd(n, 2rc + r − 1)`, and Lemma 2.2 ("Page 8 of 33"). §3.1, "Page 9 of 33": the star map,
  the Weyl discriminant `D^{G_β}` and `Δ^{G_β}`, and relation (3.2) with the faithful character
  `ε` and the normalization `d_F(d_r) |n|_F^{r/2}`, checked on the page image. "Page 10 of 33":
  Remarks 3.1 and 3.3.
- Y. Z. Flicker and D. A. Kazhdan, *Metaplectic correspondence*, Publ. Math. IHÉS 64 (1986),
  53–110. Source `flicker-kazhdan-1986-metaplectic-correspondence`. §26, printed pp. 95–96: the
  definition of "`π̃` corresponds, or lifts, to `π`" by the character relation (26.1), and the
  theorem on square-integrable representations. §2, printed p. 58: the covers `G̃_m` with cocycle
  `σ(g, g') (det g, det g')^m`. §4, printed p. 60: the star map and the property `x* = s(xⁿ)` for
  diagonal `x`.
- D. A. Kazhdan and S. J. Patterson, *Towards a generalized Shimura correspondence*, Adv. Math.
  60 (1986). Printed p. 163: `char(F) = 0` and `G̃ = G̃^(c)`. §2, printed pp. 181–182: the
  function `u` and Theorem 2.1.
  §4, printed pp. 200–201: `t₀(g) = s(g)ⁿ`, `t = t₀ u` and Theorem 4.1.
- G. Henniart and B. Lemaire, II.2.10, for the discriminant `D_G`, as recorded in the docstring of
  `Langlands.BaseChange.weylDiscriminant`.
