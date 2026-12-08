# Self-dual measures and unit Haar measures on finite products of algebras

`SelfDualPiStatement` is a proposition; this module states it and does not prove it. It also
defines orthogonal sums of bilinear forms on finite products and on binary products.

## Definitions

- `piBilinForm B`, for bilinear forms `B i` on modules `C i` indexed by a finite type, is the
  bilinear form `((v_i), (v'_i)) ↦ ∑ i, B i (v_i) (v'_i)` on `∏ C i` (`piBilinForm_apply`).
- `prodBilinForm B₁ B₂` is the bilinear form `((v, w), (v', w')) ↦ B₁ v v' + B₂ w w'` on `V × W`
  (`prodBilinForm_apply`).

## Statement

Let `F` be a nonarchimedean local field (`IsNonarchimedeanLocalField`) and `C i`, for `i` in a
finite type, finite-dimensional `F`-algebras with their module topologies and Borel σ-algebras.
The units `(C i)ˣ` and `(∏ C i)ˣ` carry Borel σ-algebras. The product `∏ C i` has the product
topology and the product σ-algebra.

1. Let `ψ` be a nontrivial continuous unitary additive character of `F` and `B i` symmetric
   nondegenerate bilinear forms. Then

   `pairingSelfDualMeasure ψ (piBilinForm B) = Measure.pi (fun i => pairingSelfDualMeasure ψ (B i))`.

2. Let `μ i` be additive Haar measures on the `C i`. Then the unit Haar measure
   `unitHaarOfAdditive (∏ C i) (Measure.pi μ)` is carried by `MulEquiv.piUnits`, the isomorphism
   `(∏ C i)ˣ ≃* ∏ (C i)ˣ`, to `Measure.pi (fun i => unitHaarOfAdditive (C i) (μ i))`.

3. The same two assertions hold for two algebras `C₁` and `C₂`, with `prodBilinForm`, the
   binary product measure `Measure.prod` and `MulEquiv.prodUnits : (C₁ × C₂)ˣ ≃* C₁ˣ × C₂ˣ`.

The field, the index type and the algebras may lie in different universes (the proposition has
four universe parameters). The products of measures are taken under σ-finiteness instance
hypotheses on the factor measures. These hold for Haar measures on the second countable
locally compact groups here.

## Why it is true

1. The self-dual measure of a self-dual bicharacter is the additive Haar measure for which the
   Fourier transform applied twice sends `φ` to `x ↦ φ(-x)` (`eq_selfDualMeasure_iff`). For every
   additive Haar measure the Fourier transform applied twice is a constant multiple of
   `x ↦ φ(-x)`, so it suffices to test one function with `φ(0) ≠ 0`. Take the indicator of a
   product of compact open subgroups. The bicharacter of `piBilinForm B` is the product of the
   bicharacters of the `B i`, so by Fubini the Fourier transform of a product function for the
   product measure is the product of the Fourier transforms. The constant for the product
   measure is then the product of the constants, which are all `1`.
2. The units of a product are the product of the units, and `Units.val` of the product is the
   product of the maps `Units.val`. The left-multiplication modulus `distribHaarChar` of a
   product is the product of the moduli, since left multiplication by `(u_i)` acts factorwise
   on the product Haar measure. The restriction to the open set of units, and the density
   `distribHaarChar⁻¹`, are compatible with finite products of measures.

## Use

The centralizer algebra of a semisimple element of a product of general linear groups is a
product of central simple algebras over finite extensions of the base field, and its trace
form is the orthogonal sum of the trace forms of the factors. This statement identifies the
unit Haar measure of the self-dual measure of the trace form with the product of the factor
measures. On a factor with centre `K_i`, the trace form is `Tr_{K_i/F}` of the reduced trace
pairing, and the bicharacter `ψ(Tr_{K_i/F}(·))` is the reduced-trace bicharacter for the
character `ψ ∘ Tr_{K_i/F}` of `K_i`. So the factor measures are the reduced-trace unit measures
`reducedTraceUnitHaar` used in the germ identity on products of inner forms. In the singular orbital comparison of unramified
base change, the product decomposition applies to the centralizer of the base point and to the
twisted centralizer.
