# Split ranks of regular centralizers at a split chart

Let `c : UnramifiedChart σ (rationalPrimePlace p) n` be an unramified chart
of a unitary similitude group `G` (`E` totally real, `K` a CM quadratic
extension of `E`, `A` a central simple `K`-algebra with an involution `σ`
of the second kind). Let `D : TestDatum c θ nfun j` be a test datum, with
unramified extension `L = D.extension.field` of `ℚ_p = BaseField p` of
degree `l = localDegree p θ nfun * j` and arithmetic Frobenius `φ`. The
extension group is `G(L) = D.ExtensionPoints`, with the Frobenius twist
`D.twist` and the ordered norm `D.norm δ = δ · φ(δ) ⋯ φ^{l-1}(δ)`.

The module proves Part 3 of the regular case of Kottwitz's matching
(`CentralizerSplitRanksAgreeAt`, in `KottwitzSplitChartRegularParts`) when
every place of `E` above `p` splits in `K`:

> `centralizerSplitRanksAgreeAt_of_split hsplit D hreg`: let
> `hsplit : IsSplitAbovePrime E K p` and let `gamma ∈ G(ℚ_p)` be regular
> semisimple (`hreg : IsRegularSemisimple D.geometric gamma`). Let `x` be
> stably conjugate to `gamma` and let `δ ∈ G(L)` satisfy
> `D.IsNormOf gamma δ`. Take any connected reductive model `IF` of the
> centralizer of `x` and any model `IU` of the `φ`-twisted centralizer of `δ`
> (`CentralizerModel`, in `KottwitzOrbitalCentralizer`). Then
> `GroupScheme.splitRank IF.group = GroupScheme.splitRank IU.group`.

The proof shows that `IF.group` and `IU.group` are isomorphic group schemes
over `ℚ_p` and applies `GroupScheme.splitRank_eq_of_iso`.

This matches the classical picture. Arthur and Clozel, *Simple Algebras,
Base Change, and the Advanced Theory of the Trace Formula* (1989),
Chapter 1, proof of Lemma 1.1 (printed pp. 3–4), observe that the
`σ`-centralizer `G_{x,σ}` of `x ∈ GL_n(E)` lies in the centralizer `G_u` of
`u = Nx`. Its `F`-structure is `z ↦ x z^σ x⁻¹`, which makes it an inner form
of `G_u`. Here `u` is regular semisimple, so its centralizer is a torus, and
an inner twist of a torus is trivial. The module does not use this cocycle
argument. It builds the isomorphism explicitly at a split prime, where
`G` is a product of general linear groups and the multiplier group.

## The argument

Fix `hsplit`. Write `x_S` for the scalar extension of `x` to a commutative
`ℚ_p`-algebra `S` (`basePointsMap S x`). The chart components of `x` are the
matrices `x_w = chartEquiv c.charts x w`. Because `x` is stably conjugate to
the regular semisimple `gamma`, each `x_w` has a separable characteristic
polynomial (`charpoly_chart_of_isStablyConjugate`,
`separable_chart_of_isRegularSemisimple`).

1. **Commutants of `x` are commutative**
   (`commute_of_commute_basePointsMap`). Over any commutative
   `ℚ_p`-algebra `S`, two points of `G(S)` that commute with `x_S` commute
   with each other. At a split prime `G(S)` is
   `∏_{upper w} GL_n(K_w ⊗[ℚ_p] S) × Sˣ` (`extensionPointsEquiv`), and the
   upper components of `x_S` are the images of the matrices `x_w`
   (`extensionPointsEquiv_basePointsMap`). Apply
   `commute_of_commute_map_of_separable` (in `KottwitzSplitChartDescent`)
   with coefficients `K_w ⊗[ℚ_p] S` in each upper component. The
   multiplier components commute because `S` is commutative.
2. **The norm of `δ` is conjugate to `x` in `G(L)`**
   (`exists_conj_norm_eq_extendPoints`). In each upper component, the norm
   lemma for cyclic algebras (`cyclicNormLemma`) makes the cyclic norm of
   the component of `δ` conjugate, over `K_w ⊗[ℚ_p] L`, to some
   `γ₀ ∈ GL_n(K_w)`. By `charpoly_eq_of_isNormAssociated`, `γ₀` has the
   characteristic polynomial of the chart component of `gamma`, which is
   that of `x_w` and is separable. So `γ₀` and `x_w` are conjugate over the
   field `K_w` (`TraceFormula.exists_units_conj_of_charpoly_separable`).
   The multiplier of `D.norm δ` is the multiplier of `gamma`
   (`multiplier_norm_eq_of_isNormOf`), which is the multiplier of `x`
   (`multiplier_eq_of_isStablyConjugate`). The conjugating element `h` is
   assembled from the conjugators of the upper components, with
   multiplier `1`.
3. **A twisted conjugate with base norm**
   (`exists_twistedConj_norm_eq_extendPoints`). Put `z = h⁻¹ δ φ(h)`. Since
   `φ^l = 1` on `G(L)` (`twist_iterate_eq_self`), `iteratedNorm_twistedConj`
   gives `D.norm z = h⁻¹ (D.norm δ) h = x_L`. By
   `inv_mul_iteratedNorm_mul`, `z⁻¹ x_L z = φ(x_L)`, and `φ` fixes
   `x_L` (`twist_extendPoints`), so `z` commutes with `x_L`.
4. **The twisted centralizer of `z` over `L ⊗ R`**
   (`mem_twistedCentralizer_testFrobenius_iff`). Let `R` be a commutative
   `ℚ_p`-algebra, and use the maps `ι = testBaseMap D R : ℚ_p ⊗ R → L ⊗ R`,
   `Φ = testFrobenius D R = φ ⊗ id` and `testInclusion D R : L → L ⊗ R`.
   The points `a ∈ G(L ⊗ R)` with `a⁻¹ z Φ(a) = z` are exactly the images
   under `ι` of the points of `G(ℚ_p ⊗ R)` that commute with `x`.
   - Suppose `a⁻¹ z Φ(a) = z`. The norm of `z` over `L ⊗ R` is
     `x_{L⊗R}` (`testInclusion_norm`), and `Φ^l = 1`
     (`testFrobenius_iterate`). So `iteratedNorm_twistedConj` shows that `a`
     commutes with `x_{L⊗R}`. By step 1, `a` commutes with `z`, so
     `Φ(a) = a`. The fixed points of `φ` on `L` are `ℚ_p`, since `L` is a
     cyclic algebra of degree `l` (`extensionFrobenius_fixed`). Hence the
     fixed points of `Φ` on `L ⊗ R` come from `ℚ_p ⊗ R`
     (`tensorProductMap_fixed_mem_range`), and `a = ι(s)` for a point `s`
     (`AlgebraInvolution.exists_pointsMap_eq_of_fixed`). The point `s`
     commutes with `x` because the map of points along `ι` is injective
     (`AlgebraInvolution.pointsMap_injective`).
   - Conversely, `Φ` fixes `ι(s)`, and `ι(s)` commutes with `z` by step 1.
5. **The isomorphism over `R`.** The ordinary centralizer `centralizerOn`
   of `x` over `R` consists of the points of `G(ℚ_p ⊗ R)` commuting with `x`
   (`mem_centralizerOn_id_iff`). `splitCentralizerHom D R h` sends `s` to
   `h ι(s) h⁻¹`, and it is injective. Since `z` is the twisted conjugate of
   `δ` by `h`, `TraceFormula.conj_mem_twistedCentralizer_iff` and step 4
   show that its image of the centralizer of `x` is the `φ`-twisted
   centralizer of `δ` over `R` (`map_centralizerOn`). This gives
   `splitCentralizerEquiv D R hsplit hx hN hC`, a group isomorphism between
   the two `centralizerOn` subgroups.
6. **Naturality and the group scheme isomorphism.** For a morphism
   `f : R ⟶ R'` of test algebras, `splitCentralizerHom` commutes with the
   coefficient maps along `id ⊗ f` (`splitCentralizerHom_natural`, from
   `tensorMap_comp_testBaseMap` and `tensorMap_comp_testInclusion`).
   Composing with the points isomorphisms of the models `IF` and `IU` gives
   a natural family of group isomorphisms
   `IF.group.affinePoints R ≃* IU.group.affinePoints R`. The naturality
   fields of `CentralizerModel` make the family natural. Both models are
   affine, so `GroupScheme.isoOfAffinePoints` (in
   `Langlands.GroupScheme.AffinePointIso`) yields `IF.group ≅ IU.group`.

## Auxiliary declarations

- `pointsMap_iterate`, `pointsMap_iterate_eq_self`: the iterate of a
  coefficient map on points is the coefficient map of the iterate.
- `map_iterate_tmul`, `map_iterate_eq_self`: iterates of `f ⊗ id` on
  `L ⊗[F] R`.
- `map_iteratedNorm`: a homomorphism intertwining two endomorphisms
  carries ordered norms to ordered norms.
- `basePointsMap S`: scalar extension from `G(ℚ_p)` to `G(S)` along the
  structure map. `pointsMap_basePointsMap`: a `ℚ_p`-algebra map carries
  `x_S` to `x_T`. `restrictScalars_eq_toAlgHom`: every `ℚ_p`-algebra map
  out of `ℚ_p` is the structure map.
- `extendPoints_eq_basePointsMap`: `D.extendPoints` is `basePointsMap L`.
  `norm_eq_iteratedNorm`: `D.norm` is `iteratedNorm D.twist l`.
- `extensionFrobenius_iterate`, `testFrobenius_comp_testBaseMap`,
  `testFrobenius_comp_testInclusion`, `testBaseMap_injective`,
  `testFrobenius_fixed`, `pointsMap_restrictScalars_comp` and
  `testInclusion_twist`: the identities between the coefficient maps used
  in step 4.
