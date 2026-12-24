# Uniqueness of dual simple Tits elements for pinned dual groups

The module `Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTitsUnique` proves

```
PinnedDualGroup.simpleTitsUnique : PinnedDualGroup.SimpleTitsUniqueStatement.{u, v, w}
```

in two steps. First it proves the conditional form

```
PinnedDualGroup.simpleTitsUnique_of_centralizer
    (hC : PinnedDualGroup.CentralizerStatement.{u, v, w}) :
    PinnedDualGroup.SimpleTitsUniqueStatement.{u, v, w}
```

Then `simpleTitsUnique` applies it to `PinnedDualGroup.centralizer`, the proof of
`CentralizerStatement` in `Langlands.Endoscopy.Cover.PinnedDualCentralizer`.

Both statements are in `Langlands.Endoscopy.Cover.PinnedDualGroup`. `SimpleTitsUniqueStatement`
says that for every pinned dual group `D : PinnedDualGroup P b L` and every simple index
`i ∈ b.support`, two matrices `m`, `m'` with
`TransferFactor.IsDualSimpleTitsElement L.group P D.torusEmbedding D.rootEmbedding i m` (and the
same for `m'`) are equal. Each of `m` and `m'` may be built from its own root homomorphism `u`
of the negative simple coroot. This `u` is any abstract homomorphism
`Multiplicative ℂ →* GL_n(ℂ)` with values in `L.group` over `1` and the right torus
equivariance. No continuity or algebraicity of `u` is assumed. `CentralizerStatement` says that
a matrix of `L.group` over `1` commuting with every `j(t) = D.torusEmbedding t` lies in the
image of `j`. The conditional theorem takes it as the hypothesis `hC`. The module
`Langlands.Endoscopy.Cover.PinnedDualCentralizer` proves it from the description of the
centralizer of a maximal torus of a connected reductive group as the torus itself.

The proof shows that every such `m` is the matrix of the pinned lift of the simple reflection,
`D.matrix (D.titsPoint hi)` (`PinnedDualGroup.eq_matrix_titsPoint`). This lift is the dual simple
Tits element constructed in `Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTits`. The argument
is an elementary computation in the image of the binary special linear group of the simple root.
It uses the torus equivariance and the additivity of `u`, the injectivity of the two root maps,
and the centralizer hypothesis.

## Identities in `SL₂`

Write `x(c) = upper c`, `y(c) = lower c` and `diag s` for the elements of
`Langlands.GroupScheme.SpecialLinear.BinaryPresentation`, with
`w = x(1) y(-1) x(1) = [[0,1],[-1,0]]`. The section `Matrices` proves, by computing the
matrices entry by entry:

* `coe_upper`, `coe_lower`, `coe_diag`: the matrices `[[1,c],[0,1]]`, `[[1,0],[c,1]]` and
  `[[s,0],[0,s⁻¹]]`;
* `upper_add'`, `lower_add'`, `upper_zero'`, `lower_zero'`: additivity and `x(0) = y(0) = 1`;
* `lower_upper_lower`: `y(-1) x(1) y(-1) = w`;
* `upper_neg_mul_weyl`: `x(-c) w = w y(c)`;
* `upper_mul_lower`: if `s = 1 + b c` is a unit, then `x(b) y(c) = y(c/s) diag(s) x(b/s)`;
* `weyl_mul_weyl`: `w(a) w(-b) = diag(a/b)` for `a, b ≠ 0`, where
  `w(a) = x(a) y(-a⁻¹) x(a)`.

## The rank-one argument in an abstract group

The section `Abstract` works in a group `G` with a commutative group `A`, homomorphisms
`J : A →* G`, `φ : SL₂(ℂ) →* G` and `χ : A →* ℂˣ`, under these hypotheses:

* `χ` is surjective;
* `J t φ(x(c)) J t⁻¹ = φ(x(χ(t) c))` and `J t φ(y(c)) J t⁻¹ = φ(y(χ(t)⁻¹ c))`;
* `c ↦ φ(x(c))` and `c ↦ φ(y(c))` are injective.

Its results:

* `torus_mul_diag`: `J t` commutes with `φ(diag s)`. By `weyl_mul_weyl`,
  `diag s = w(s) w(-1)`. Conjugation by `J t` turns this into `w(χ(t) s) w(-χ(t))`, which is
  again `diag s`.
* `lower_eq_zero_of_eq_upper`: `φ(y(c)) = φ(x(d))` forces `c = 0`. Conjugating by `t` with
  `χ(t) = 2` gives `φ(y(c/2)) = φ(x(2d))`, so `φ(y(c)) = φ(y(c/2))² = φ(x(4d))`. Comparing with
  `φ(x(d))` gives `d = 0`, and then `c = 0`.
* `lower_unique`: if `σ` commutes with every `J t` and
  `φ(y(a)) σ φ(x(e)) = φ(y(a')) J(t') φ(x(e'))`, then `a = a'`. With `c = a - a'` and
  `d = e' - e` this reads `φ(y(c)) σ = J(t') φ(x(d))`. Conjugating by `t` with `χ(t) = 2` gives
  `φ(y(c/2)) σ = J(t') φ(x(2d))`. Eliminating `σ` gives
  `φ(y(c/2 - c)) = J(t') φ(x(d)) J(t')⁻¹ = φ(x(χ(t') d))`, so `c = 0` by the previous item.
* `torus_eq_one`: let `U : Multiplicative ℂ →* G` satisfy
  `J t U(c) J t⁻¹ = U(χ(t)⁻¹ c)`, and suppose `φ(w) J(t₀) = φ(x(1)) U(-1) φ(x(1))`. Then
  `J(t₀) = 1`. Write `τ = J(t₀)` and `ν = χ(t₀)`.
  1. The hypothesis gives `U(-1) = φ(y(-1)) τ φ(x(ν⁻¹ - 1))`. Conjugating by `t` with
     `χ(t) = z⁻¹` gives `U(-z) = φ(y(-z)) τ φ(x(z⁻¹ (ν⁻¹ - 1)))` for every `z ≠ 0`.
  2. Suppose `κ = ν⁻¹ - 1 ≠ 0`. Choose a scalar `v ∉ {0, -1, κ⁻¹}` and expand
     `U(-1) U(-v) = U(-(1 + v))`. Rewrite the middle factor `φ(x(κ) y(-v))` with
     `upper_mul_lower` at `s = 1 - κ v`. The left side becomes
     `φ(y(-1 - ν⁻¹ v/s)) (τ φ(diag s) τ) φ(x(…))`, where `τ φ(diag s) τ` commutes with the
     torus by `torus_mul_diag`. By `lower_unique` this gives `ν⁻¹ v = v s`, that is
     `κ v (1 + v) = 0`, which is impossible. Hence `ν = 1`.
  3. With `ν = 1`, step 1 gives `U(-1) = φ(y(-1)) τ` and `U(-2) = φ(y(-2)) τ`, and `τ` commutes
     with `φ(y(-1))`. Then `U(-1)² = U(-2)` reads `φ(y(-2)) τ² = φ(y(-2)) τ`, so `τ = 1`.

## The pinned dual group

Let `a = D.simpleIndex hi` be the simple root of the pinning matched with `i`. The section works
with these data and facts:

* `PinnedDualGroup.corootValue P i : SplitDual F K T →* ℂˣ` is `t ↦ t(α_i^∨)`.
  `corootValue_surjective` shows it is surjective: for `z ∈ ℂˣ` take `r` with `r² = z` and the
  point `y ↦ r^⟨α_i, y⟩`, which takes the value `r² = z` at `α_i^∨`
  (`RootPairing.root_coroot_two`).
* `PinnedDualGroup.rootSL2Matrix hi` is `D.matrix ∘ SplitPinning.rootSL2 x a`, the matrix of the
  rank-one homomorphism `SL₂ → Ĝ` built from the normalized simple root map `x_a` and its
  negative partner `y_a`. `rootSL2Matrix_upper` shows that it sends `x(c)` to
  `D.rootEmbedding i (ofAdd c)`, and `rootSL2Matrix_lower` that it sends `y(c)` to the matrix of
  `y_a(c)` (`SplitPinning.rootSL2_upper`, `rootSL2_lower`, `rankData_xp`, `rankData_xm`).
* `matrix_titsPoint_eq`: the matrix of the pinned lift is the image of `w`. This uses
  `SplitPinning.titsNormalizerPoint_eq_negPoint` (`n_a = y_a(-1) x_a(1) y_a(-1)`) and
  `lower_upper_lower`.
* `negRootEmbedding_eq`: the negative root homomorphism
  `PinnedDualGroup.negRootEmbedding hi` sends `c` to the image of `y(c)`, by
  `upper_neg_mul_weyl`.
* `rootSL2Matrix_conj_upper` and `rootSL2Matrix_conj_lower`: the torus equivariance, with
  `χ = corootValue P i`. They come from `PinnedDualGroup.isDualRootHom` and
  `isDualRootHom_negRootEmbedding`, using `t(-α_i^∨) = t(α_i^∨)⁻¹`.
* `rootSL2Matrix_upper_inj` and `rootSL2Matrix_lower_inj`: injectivity, from
  `PinnedDualGroup.rootEmbedding_injective`. The lower case goes through the conjugate
  description of `negRootEmbedding`.

`PinnedDualGroup.eq_matrix_titsPoint` then argues as follows. Let `m` be a dual simple Tits
element built from `u`, and let `m₀` be the matrix of the pinned lift. Both act on the torus
by the simple coreflection (`titsPoint_conj_torusEmbedding`), so `m₀⁻¹ m` commutes with the
torus. It lies in `L.group` over `1`, because `m = x_i(1) u(-1) x_i(1)` is a product of such
elements. By `hC`, `m = m₀ j(t₀)` for some `t₀`. Then `torus_eq_one` applies with
`J = j`, `φ = rootSL2Matrix hi`, `χ = corootValue P i` and `U = u`, and gives `j(t₀) = 1`.
`simpleTitsUnique_of_centralizer` applies this to `m` and to `m'`, and `simpleTitsUnique`
discharges `hC` with `PinnedDualGroup.centralizer`.
