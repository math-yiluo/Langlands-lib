# The push-out of a `K₂` cover of `GL_r` with a Kazhdan–Patterson form

The module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverKazhdanPattersonProof` proves the
theorem `Langlands.Covering.BrylinskiDeligne.SplitK2Cover.kazhdanPattersonPushoutEquiv`. Its type
is the proposition
`Langlands.Covering.BrylinskiDeligne.SplitK2Cover.KazhdanPattersonPushoutEquivStatement` of the
module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverKazhdanPatterson`, for all universe
levels `u` (of the field and the coefficient group) and `v` (of the cover `E`). The theorem adds
no hypothesis to the statement.

## The statement

Let `k` be a field and `p` a split pinning of `GL_r` over `k` with diagonal coordinates
`e : Y ≃ ℤ^r` (`GeneralLinear.IsDiagonalCoordinates p e`). Let `Q` be a Weyl-invariant quadratic
form on `Y` with `Q(y) = Q_c(e(y))` for the Kazhdan–Patterson form
`Q_c = Dual.kazhdanPattersonForm r c`. Let `S : SteinbergTorusCover q M δ E` be a cover of
`GL_r(k)` by `K₂(k)` with this form and bisector datum `δ`, and let `s` be a Steinberg symbol of
`k` with values in a commutative group `A` with `a^n = 1` for all `a`, where `(n : k) ≠ 0`. Let
`ρ` be a homomorphism from the (central) kernel of the Steinberg group of `SL_{r+1}(k)` to `A`
that sends the torus defect of every simple root at `(x, y)` to `s(x, y)⁻¹`. The statement
asserts that the push-out `SplitK2CoverPushout.Cover S s` of `S` along `s` is isomorphic to the
extension of `KazhdanPatterson.steinbergKPCocycle hc ρ n hn hA s.toPairing c`, by an
isomorphism that is the identity on `A` and lies over `GeneralLinear.rationalPointsEquiv`.

## The proof

The proof applies the recognition theorem
`KazhdanPatterson.exists_mulEquiv_steinbergKPCocycle` of the module
`Langlands.Covering.KazhdanPatterson.KPRecognition`, which describes the extension of
`steinbergKPCocycle` by two properties: the multiplication law on the lifts of the torus line
`x ↦ diag(x, 1, …, 1)`, and the commutators of these lifts with the lifts of one coroot line.
Both are read off from the torus part of the cover. In the push-out that part is the tensor
symbol cover `TorusSymbol.Extension` of the bisector `D = δ.bisector.form` and of `s`, mapped by
`SplitK2CoverPushout.torusLift`.

The module declares the following.

- `kazhdanPattersonForm_single`: `Q_c(e_a) = c`, from
  `Dual.two_mul_kazhdanPattersonForm` (`2 Q_c(y) = (2c + 1)(∑ yᵢ)² − ∑ yᵢ²`).
- `polarization_kazhdanPattersonForm_single_sub`: for `a ≠ b` the polarization of `Q_c` at
  `(e_a, e_a − e_b)` is `−1`, from `Dual.polarBilin_kazhdanPattersonForm` (the polarization is
  `(2c + 1)(∑ yᵢ)(∑ zᵢ) − ∑ yᵢ zᵢ`).
- `rationalPointsEquiv_cocharacterPoint`: in diagonal coordinates the cocharacter point `y(x)`
  is the diagonal matrix `diag(x^{e(y)_i})` (the first clause of `IsDiagonalCoordinates`).
- `exists_mulEquiv_steinbergKPCocycle_zero` (private): for `r = 0` the group `GL_0(k)` is
  trivial, so a central extension of it by `A` and the extension of `steinbergKPCocycle` are
  both identified with `A` by their inclusions.
- `cocharacterLift S s y x`: the image under `torusLift` of the distinguished section of the
  tensor symbol cover at the cocharacter point `y(x)`. `rightHom_cocharacterLift` gives its
  image `diag(x^{e(y)_i})` in `GL_r(k)`. `cocharacterLift_mul` gives the multiplication law
  `ℓ_y(x) ℓ_y(x') = s(x, x')^{D(y, y)} ℓ_y(x x')`, from `TorusSymbol.sectionMap_mul` and
  `TorusSymbol.symbol_cocharacterPoint`. `cocharacterLift_commutator` gives the commutator
  `ℓ_y(x) ℓ_z(x') ℓ_y(x)⁻¹ ℓ_z(x')⁻¹ = s(x, x')^{D(y, z) + D(z, y)}`, from
  `TorusSymbol.commutator_cocharacterPoint` and the skew symmetry `SteinbergSymbol.mul_swap`.
- `pushoutProjection S s`: the projection of the push-out to `GL_r(k)`, that is
  `rationalPointsEquiv` after `rightHom`. It is surjective, and its kernel is the image of `A`
  (`range_inl_eq_ker_pushoutProjection`).
- `exists_mulEquiv_steinbergKPCocycle_pushout`: the statement for fixed data. For `r = 0` it
  is the private lemma above. For `r = m + 1` it checks the hypotheses of the recognition
  theorem with `W` the push-out, `ι` the inclusion of `A`, `q = pushoutProjection S s` and
  `H = s.toPairing`:
  - the pairing `H` is skew (`SteinbergSymbol.mul_swap`), and `ρ` sends the torus defects of the
    simple roots to `H⁻¹` by hypothesis;
  - the torus line: let `y₀ = e⁻¹(e_0)`. Then `τ₁(x) = ℓ_{y₀}(x)` lies over
    `diag(x, 1, …, 1)`, and `D(y₀, y₀) = Q(y₀) = Q_c(e_0) = c` (the bisector has diagonal `Q`),
    so `τ₁(x) τ₁(x') = s(x, x')^c τ₁(x x')`;
  - the coroot line, for `m > 0`: take `b = 1`. The last clause of `IsDiagonalCoordinates`
    gives a coroot `y₁` with `e(y₁) = e_0 − e_b`, so `ℓ_{y₁}(x)` lies over the matrix with
    entries `x` at `0`, `x⁻¹` at `b` and `1` elsewhere. Since `D + D^t` is the polarization of
    `Q` (`Bisector.polarization_eq`), `D(y₀, y₁) + D(y₁, y₀)` is the polarization of `Q_c` at
    `(e_0, e_0 − e_b)`, which is `−1`. So the commutator of `τ₁(v)` and `ℓ_{y₁}(x)` is
    `s(v, x)⁻¹ = s(x, v)`, as the recognition theorem requires.
- `kazhdanPattersonPushoutEquiv`: the theorem, which introduces the data of the statement and
  applies `exists_mulEquiv_steinbergKPCocycle_pushout`.

## Mathematical origin

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
§0.1 (printed pp. 39 and 41), construct the covers of `GL_r` that the Library builds as
`steinbergKPCocycle`. W. T. Gan and F. Gao, *The Langlands–Weissman program for
Brylinski–Deligne extensions*, Astérisque 398 (2018), §16.2 (printed pp. 267–268), state that
the Brylinski–Deligne covers of `GL_r` whose bilinear form has `B(e_i, e_i) = 2c` and
`B(e_i, e_j) = 2c + 1` for `i ≠ j` (the polarization of `Q_c`) are those of Kazhdan and
Patterson. The proof in this module is not taken from either source: it compares the two
covers through their torus parts and the recognition theorem, instead of comparing explicit
cocycles.

## Scope

The theorem holds for every field `k`, every `r` (including `r = 0`) and every coefficient
group `A` of exponent dividing an integer invertible in `k`, with no topology involved.
