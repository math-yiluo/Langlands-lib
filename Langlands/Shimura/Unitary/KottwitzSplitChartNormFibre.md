# Uniqueness of the twisted class in a regular norm fibre at a split chart

Let `c : UnramifiedChart σ (rationalPrimePlace p) n` be an unramified chart
of a unitary similitude group (`E` totally real, `K` a CM quadratic
extension of `E`, `A` a central simple `K`-algebra with an involution `σ`
of the second kind). Let `D : TestDatum c θ nfun j` be a test datum, with
unramified extension `L = D.extension.field` of `ℚ_p` of degree
`l = localDegree p θ nfun * j`, arithmetic Frobenius `φ`, and embedding
`e : L → Q̄_p`. The extension group is `G(L) = D.ExtensionPoints`, with the
Frobenius twist `D.twist` and the ordered norm
`D.norm δ = δ · φ(δ) ⋯ φ^{l-1}(δ)`. `D.IsNormOf gamma δ` says that the norm of
`δ` is conjugate to `gamma ∈ G(ℚ_p)` in the geometric group `G(Q̄_p)`.

The module proves Part 2 of the regular case of Kottwitz's matching
(`NormFibreIsTwistedClassAt`, in `KottwitzSplitChartRegularParts`) at every
regular semisimple `gamma` when every place of `E` above `p` splits in `K`:

> `normFibreIsTwistedClassAt_of_split`: if `IsSplitAbovePrime E K p` and
> `gamma` is regular semisimple, then any two `δ, δ' ∈ G(L)` with
> `D.IsNormOf gamma δ` and `D.IsNormOf gamma δ'` are Frobenius twisted
> conjugate: `y⁻¹ δ φ(y) = δ'` for some `y ∈ G(L)`.

The claim is pairwise: the norm fibre over a regular semisimple `gamma` is
either empty or a single twisted class. It can be empty. For example, if
`l = 2` and the multiplier of `gamma` is `p`, then the multiplier of every
ordered norm is a norm from the unramified quadratic extension `L`, which
has even valuation, so no `δ` has a norm conjugate to `gamma`.

At a split prime, `G(L)` is a product of groups `GL_n(K_w ⊗[ℚ_p] L)` and
`L^×` (`KottwitzSplitChartExtension`). The statement then follows factor
by factor from the norm lemma for cyclic algebras: Henniart and Lemaire,
*Changement de base et induction automorphe pour GL_n en caractéristique
non nulle*, Mém. SMF 124 (2011), §I.2.2 (the Library's `cyclicNormLemma`).
For a cyclic field extension this is Arthur and Clozel, *Simple Algebras,
Base Change, and the Advanced Theory of the Trace Formula* (1989),
Chapter 1, Lemma 1.1.

## The test datum's extension over the chart's base field

The chart's base field `BaseField p` is identified with `ℚ_p` by
`baseFieldEquiv p`. `L` is a `BaseField p`-algebra through
`D.extensionAlgebra`.

- `TestDatum.extensionFrobeniusEquiv` is `φ` as an automorphism over
  `BaseField p`. `isCyclicAlgebra_extensionFrobeniusEquiv`: it makes `L` a
  cyclic algebra of degree `l` over `BaseField p` (`IsCyclicAlgebra`). This
  is transported from `D.extension.cyclic` over `ℚ_p`. Finiteness and
  rank are transported along `baseFieldEquiv p`
  (`algebraMap_baseField_comp`), and the order of `φ` is compared through
  the underlying ring automorphisms.
- `TestDatum.map_norm_of_twist`: let `Ψ : G(L) → GL_m(R)` be a
  homomorphism with `Ψ(φ(δ)) = τ(Ψ(δ))` entrywise, for an automorphism `τ`
  of a commutative `k`-algebra `R`. Then `Ψ` sends the ordered norm
  `D.norm δ` to the cyclic norm `cyclicNorm τ l (Ψ δ)`.
- `TestDatum.twist_eq_pointsMap`: the twist is the map of points along
  `D.extensionFrobenius`.
- `TestDatum.multiplierFactor` is the multiplier as a `1 × 1` matrix. It
  intertwines the twist with `φ` (`multiplierFactor_twist`), and its
  determinant is the multiplier (`det_multiplierFactor`).

## The upper factors

Fix `hsplit : IsSplitAbovePrime E K p`.

- `upperFactor D hsplit w : G(L) → GL_n(K_w ⊗[ℚ_p] L)` is the component
  of `extensionPointsEquiv` at an upper place `w`. By `upperFactor_val`
  its matrix is the chart component `extensionChart c L (δ.1.1) w`.
- `factorFrobenius D w` is `φ` on the right factor of `K_w ⊗[ℚ_p] L`
  (`tensorFactorAut`), a `K_w`-algebra automorphism.
  `map_extensionFrobenius_eq` identifies it with `id ⊗ φ`.
- `upperFactor_twist`: `upperFactor` sends the twist to the entrywise
  action of `factorFrobenius`. This follows from
  `extensionPointsEquiv_pointsMap_fst`.
- `ext_of_upperFactor`: two points of `G(L)` with the same upper factors
  and the same multiplier are equal, since `extensionPointsEquiv` is
  injective.
- `isCyclicAlgebra_factorFrobenius`: `K_w ⊗[ℚ_p] L` with
  `factorFrobenius D w` is a cyclic `K_w`-algebra of degree `l`. This is
  `cyclicAlgebraBaseChange` (base change of a cyclic algebra over a
  characteristic-zero field to the field `K_w`).
- `det_entrywiseAut` (the determinant of an entrywise image is the image
  of the determinant) and `charpoly_map_conj` (conjugation does not change
  the characteristic polynomial after a change of coefficients) are
  auxiliary matrix identities.

## Comparison with the geometric chart

Fix a geometric chart `C : GeometricChart c θ`. It has place embeddings
`ι_i : K_w → Q̄_p` at `w = harrisPlace p θ i` and coordinates on
`Q̄_p ⊗ A` that extend the chart (`GeometricChart.extendsChart`).
`BaseField p` acts on `Q̄_p` through `baseEmbedding p` (a local instance of
the section).

- `GeometricChart.placeEmbedding_completionMap`: for `n > 0`, `ι_i` restricts on
  `ℚ_p` to `baseEmbedding p`. This is read off a diagonal entry of
  `extendsChart` at a scalar, so it needs a matrix entry and hence
  `n > 0`.
- `placeAlgHom` and `extensionAlgHom` are `ι_i` and `e` as homomorphisms
  over `BaseField p`. `placeTensorEmbedding C D hn i :
  K_w ⊗[ℚ_p] L → Q̄_p` is `k ⊗ x ↦ ι_i(k) · e(x)`
  (`Algebra.TensorProduct.lift`), with `placeTensorEmbedding_tmul` and
  `placeTensorEmbedding_algebraMap` (on `K_w` it is `ι_i`). Despite its
  name it is only a coefficient homomorphism: `K_w ⊗[ℚ_p] L` is in general
  a product of fields, and the map need not be injective. The proof uses
  only the injectivity of its restriction `ι_i` to `K_w`.
- `extensionChart_map_placeTensorEmbedding`: the chart over `L` at `w`,
  followed entrywise by `placeTensorEmbedding`, is the geometric chart at
  `i` along `e`. On a pure tensor `x ⊗ a` both sides are
  `e(x) · ι_i(c(1 ⊗ a)_w)` entrywise, by `extendsChart`. Both sides are
  additive, so the identity follows by induction on tensors.
- `charpoly_eq_of_isNormAssociated`: let `D.IsNormOf gamma δ`, and let
  `γ₀ ∈ GL_n(K_w)` be associated with the upper factor `δ_w`
  (`IsNormAssociated`). Then `γ₀` and the chart component `gamma_w` have
  the same characteristic polynomial. Proof: choose `i` with
  `harrisPlace p θ i = w` (`KottwitzDual.harrisPlace_surjective`). The
  characteristic polynomial over `K_w` is determined by its image under
  the injective `ι_i`. After `ι_i`, the image of `γ₀` is conjugate to the
  image of the cyclic norm of `δ_w` under `placeTensorEmbedding`. By
  `map_norm_of_twist` and `upperFactor_twist`, that cyclic norm is the
  upper factor of `D.norm δ`. By `extensionChart_map_placeTensorEmbedding`,
  its image is the geometric component of `D.norm δ` at `i`. That component
  is conjugate to the geometric component of `gamma`, which is `gamma_w`
  mapped by `ι_i` (`pointMatrices_baseGeometricPoints`,
  `charpoly_pointMatrices_of_conj`).

## The proof of `normFibreIsTwistedClassAt_of_split`

- `multiplier_norm_eq_of_isNormOf`: if `D.IsNormOf gamma δ`, then the
  multiplier of `D.norm δ`, embedded by `e`, is the multiplier of `gamma`
  embedded by `baseEmbedding p`. The multiplier group is commutative, so
  conjugation does not change it.

Let `δ, δ'` have norms stably conjugate to the regular semisimple `gamma`.

1. Upper factors. Fix an upper place `w`. If `n = 0` the factor group is
   trivial. Otherwise, by part 1 of `cyclicNormLemma` for the cyclic
   `K_w`-algebra `K_w ⊗[ℚ_p] L`, `δ_w` and `δ'_w` are associated with some
   `γ₀, γ₀' ∈ GL_n(K_w)`. By `charpoly_eq_of_isNormAssociated` both have
   the characteristic polynomial of `gamma_w`, which is separable
   (`separable_chart_of_isRegularSemisimple`). So `γ₀` and `γ₀'` are
   conjugate in `GL_n(K_w)`
   (`TraceFormula.exists_units_conj_of_charpoly_separable`). The cyclic
   norms of `δ_w` and `δ'_w` are conjugate in `GL_n(K_w ⊗ L)` to the base
   changes of `γ₀` and `γ₀'`, so they are conjugate to each other. Part 3
   of `cyclicNormLemma` then gives `x_w` with
   `x_w⁻¹ δ_w φ(x_w) = δ'_w`.
2. Multiplier. The multipliers of `D.norm δ` and `D.norm δ'` both map
   under `e` to the image of the multiplier of `gamma` under
   `baseEmbedding p` (`multiplier_norm_eq_of_isNormOf`). Injectivity of
   `e` identifies the two norm multipliers in `L^×`. (The multipliers of
   `δ` and `δ'` themselves need not be related to that of `gamma` in this
   way: only their ordered norms are.) By `map_norm_of_twist` applied to `multiplierFactor`,
   the cyclic norms of the `1 × 1` matrices `μ(δ)` and `μ(δ')` for `L / ℚ_p`
   are equal. Part 3 of `cyclicNormLemma` with `n = 1` gives a `1 × 1`
   matrix `x_μ` with `x_μ⁻¹ μ(δ) φ(x_μ) = μ(δ')`. Taking determinants
   (`det_entrywiseAut`, `det_multiplierFactor`), the scalar
   `d = det x_μ ∈ L^×` satisfies `d⁻¹ μ(δ) φ(d) = μ(δ')`.
3. Assembly. Let `y ∈ G(L)` have upper factors `x_w` and multiplier `d`
   (the inverse of `extensionPointsEquiv`). Then `y⁻¹ δ φ(y)` and `δ'`
   have the same upper factors, by `upperFactor_twist` and step 1, and the
   same multiplier, by step 2. So they are equal (`ext_of_upperFactor`).
