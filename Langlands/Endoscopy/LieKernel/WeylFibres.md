# Fibres and images of the orbit maps of the Cartans

Module `Langlands.Endoscopy.LieKernel.WeylFibres`.

Let `F` be a nonarchimedean local field of characteristic zero and `G` an affine group scheme
over `F`, locally of finite type. Write `𝔤 = Space G` for its rational Lie algebra with the
adjoint action `g • w` of the rational points `G(F)`, `Cartan G x` for the kernel of `ad x`,
`torus G x` (written `T`) for the stabilizer of `x` in `G(F)`, `N(T)` for the normalizer of
`T` in `G(F)` and `weylOrder G x` for the cardinality of `T \ N(T)`.

This module provides the combinatorial part of the Weyl integration formula on `𝔤`: for every
regular point `x` it parametrizes regular orbits meeting `Cartan G x` by the orbit map
`(Z, T g) ↦ g⁻¹ • Z`, counts the fibres of that map over the generic points of the Cartan, and,
for a set of representatives of the conjugacy classes of Cartans (`Cartans G`), shows that the
images of the generic points are disjoint, cover the regular set, and are measurable. These are
the combinatorial facts behind the Weyl integration formula `WeylStatement` of
[Weyl](Weyl.md) (whose source is J.-L. Waldspurger, *Une formule des traces locale pour les
algèbres de Lie p-adiques* (1995), I.6(2), pp. 45–46): every regular point lies in the image of
the generic points of exactly one Cartan `Cartan G x` of the transversal, with exactly
`weylOrder G x` preimages there. They are the facts recorded in R. E. Kottwitz, *Harmonic
analysis on reductive p-adic groups and Lie algebras*, in *Harmonic Analysis, the Trace Formula,
and Shimura Varieties*, Clay Math. Proc. 4 (2005), §7.6, p. 423: the fibre of
`(T\G) × 𝔱_reg → 𝔤` through `(g, X)` has `|W_T|` elements, and the regular semisimple set is
the disjoint union (7.6.2) of the images over representatives `T` of the rational classes of
maximal tori.

## The orbit map

- `orb hx : Cartan G x × LeftQuotient (torus G x) → 𝔤`, for `hx : Regular G x`, is the map
  `(Z, T g) ↦ g⁻¹ • Z`. It is defined by descending `g ↦ g⁻¹ • Z` to the left coset space; this
  is well defined because every element of the torus fixes every vector of the Cartan
  (`WeylCartanFacts.smul_eq_of_mem_cartan`, which uses the regularity of `x`).
- `orb_mk`, `orb_leftQuotientMap`: `orb hx (Z, T g) = g⁻¹ • Z`, for the coset written with
  `Quotient.mk` and with `leftQuotientMap` respectively (both hold by definition).
- `continuous_orb`: `orb hx` is continuous. The map `id × (g ↦ T g)` is an open quotient map,
  and composed with it `orb hx` becomes `(Z, g) ↦ g⁻¹ • Z`, which is continuous because the
  adjoint action is (`Weighted.RationalLie.adjoint_continuous`).
- `measurable_orb`: `orb hx` is measurable. Here `𝔤` is second countable as a
  finite-dimensional space over `F`, so is the Cartan, and the Borel σ-algebra of the product
  contains its open sets.

## The generic points

- `generic x` is the set of `Z ∈ Cartan G x` with `Cartan G Z = Cartan G x`.
- `cartan_eq_iff`: for `Z ∈ Cartan G x`, `Cartan G Z = Cartan G x` exactly when `ad Z` is
  injective on the range of `ad x`. Proof: `𝔤` is the direct sum of `Cartan G x` and the range
  of `ad x` (`WeylCartanFacts.isCompl_cartan_range`), and `ad Z` vanishes on the commutative
  Cartan (`WeylCartanFacts.lie_eq_zero_of_mem_cartan`); so a vector `V + Q` lies in the kernel
  of `ad Z` exactly when `⁅Z, Q⁆ = 0`. Conversely an element of the range of `ad x` killed by
  `ad Z` lies in `Cartan G Z`, which meets that range only in `0` when it equals `Cartan G x`.
- `isOpen_generic`: `generic x` is open in `Cartan G x`. For `Z` in the Cartan, `ad Z` maps
  the range `Q` of `ad x` into itself (`WeylLinear.lie_mem_range`). Writing `A(v)` for the
  endomorphism `q ↦ π ⁅v, q⁆` of `Q`, with `π` the projection of `𝔤` onto `Q` along the
  Cartan, `A(Z)` is the restriction of `ad Z` to `Q`, so by `cartan_eq_iff` the generic set is
  the set where the determinant of the matrix of `A(Z)` in a basis of `Q` is nonzero. Each
  matrix entry is a linear functional in `v`, hence continuous for the module topology of `𝔤`,
  and the determinant is a polynomial in the entries.

## The fibres

- `smul_mem_cartan_of_mem_normalizer`, `smul_mem_cartan_iff_of_mem_normalizer`: an element `n`
  of `N(T)` maps `Cartan G x` into itself, and `n • v ∈ Cartan G x ↔ v ∈ Cartan G x`. Indeed
  `n • T • n⁻¹ = T` is contained in the torus of `n⁻¹ • x`, so by
  `OrbitMeasuresProof.cartan_le` the Cartan of `x` lies in the Cartan of `n⁻¹ • x`, which is
  `n⁻¹ • Cartan G x` (`WeylCartanFacts.mem_cartan_smul`).
- `generic_smul`: for `n ∈ N(T)` and `Z` generic, `Cartan G (n • Z) = Cartan G x`.
- `sendsTorus_of_cartan`: for regular `x`, `y` and `k ∈ G(F)` with
  `v ∈ Cartan G y ↔ k⁻¹ • v ∈ Cartan G x` for all `v`, `k` conjugates the torus of `x` onto the
  torus of `y` (`SendsTorus G x y k`). This follows from the description of a torus as the
  pointwise stabilizer of its Cartan (`WeylCartanFacts.mem_torus_iff`).
- `fibreMap hx hZ₀ g₀` is the map from `T \ N(T)` to the fibre of `orb hx` over
  `g₀⁻¹ • Z₀` among the generic points, sending the coset of `n` to `(n • Z₀, T n g₀)`.
- `card_fibre`: for every `y` in `orb hx '' (generic x ×ˢ univ)`,
  `Nat.card {p // p ∈ generic x ×ˢ univ ∧ orb hx p = y} = weylOrder G x`. Proof: write
  `y = g₀⁻¹ • Z₀` with `Z₀` generic; `fibreMap` is a bijection onto the fibre. It is injective
  because `T n g₀ = T n' g₀` forces `T n = T n'`. It is surjective: if `(Z, T g)` lies in the
  fibre with `Z` generic, then `Z = (g g₀⁻¹) • Z₀`, so `g g₀⁻¹` carries `Cartan G Z₀ = Cartan G x`
  onto `Cartan G Z = Cartan G x`; by `sendsTorus_of_cartan` it normalizes `T`, and its coset is
  a preimage.

## Disjointness, covering and measurability

For `C : Cartans G`, with points `C.point i` and regularity proofs `C.regular i`:

- `disjoint_image`: for `i ≠ j` the images of `generic (C.point i) ×ˢ univ` and
  `generic (C.point j) ×ˢ univ` under the respective orbit maps are disjoint. A common point
  `g⁻¹ • Z = g'⁻¹ • Z'` with `Z`, `Z'` generic gives an element `g' g⁻¹` carrying the Cartan of
  `C.point i` onto that of `C.point j`; by `sendsTorus_of_cartan` it conjugates their tori, so
  `i = j` by `C.unique`.
- `exists_mem_image`: every regular `y` lies in the image for some `i`. By `C.covers` there are
  `i` and `g` with `g` conjugating the torus of `C.point i` onto that of `y`. Applying
  `OrbitMeasuresProof.cartan_le` to both inclusions of tori gives
  `Cartan G (g⁻¹ • y) = Cartan G (C.point i)`, so `g⁻¹ • y` is a generic point of the Cartan of
  `C.point i` (it lies in its own Cartan), and `y = orb (g⁻¹ • y, T g⁻¹)`. Generic points are
  defined through the Cartan alone, so the proof needs no regularity of `g⁻¹ • y`.
- `secondCountableTopology_leftQuotient`: the left coset space of a torus is second countable
  (`TraceFormula.leftQuotient_secondCountableTopology`).
- `measurableSet_image`: `orb hx '' (generic x ×ˢ univ)` is a Borel set. The product of the
  Cartan with the coset space is locally compact and second countable, so its open subset
  `generic x ×ˢ univ` (by `isOpen_generic`) is locally compact and second countable, hence
  σ-compact; its image under the continuous map `orb hx` is σ-compact, hence a countable union
  of compact subsets of the Hausdorff space `𝔤`, hence measurable.
