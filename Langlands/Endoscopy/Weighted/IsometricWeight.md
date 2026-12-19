# Twisted weights along an isometric embedding of root arrangements

Module `Langlands.Endoscopy.Weighted.IsometricWeight`.

## Setting

Let `E`, `Es` be finite-dimensional real inner product spaces, `a ≤ E` and `as ≤ Es`
subspaces, `R ⊆ E` and `Rs ⊆ Es` finite root sets, and `ι : as →ₗᵢ[ℝ] a` a linear
isometry. For a root `α`, `restrictedRoot a α` is the vector of `a` representing the
functional `⟪α, ·⟫` on `a` (from `Langlands.LinearAlgebra.GMFamilies`).

`IsRestrictedRootComparison ι Rs R` says that the nonzero restricted roots correspond
through `ι` in both directions:

- `forward`: every `α ∈ R` with `restrictedRoot a α ≠ 0` has some `β ∈ Rs` with
  `restrictedRoot a α = ι (restrictedRoot as β)`;
- `backward`: every `β ∈ Rs` with `restrictedRoot as β ≠ 0` has some `α ∈ R` with the
  same equation.

The image of `ι` need not be all of `a`. The condition forces every nonzero restricted
root of `R` into the image of `ι`, so every root of `R` vanishes on the orthogonal
complement of that image in `a`.

This is the Euclidean shadow of the passage from a reductive group to a cover in
Waldspurger's construction of the weighted functions (J.-L. Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.4): the space `as` is the real span of the
cocharacters of the split central torus of the cover's Levi subgroup, `a` the
corresponding space of the original Levi, and `ι` is induced by the cover map.

## Main result

`IsRestrictedRootComparison.twistedWeight_eq`: if `hc : IsRestrictedRootComparison ι Rs R`
and the height families correspond on chambers,

```
∀ y : as, IsRegular Rs as y → H (posSet R (ι y)) = ι (Hs (posSet Rs y)),
```

then `twistedWeight R a H = twistedWeight Rs as Hs`.

There is no hypothesis on the values of `H` and `Hs` away from the chambers: the weight
only evaluates the height families at the parabolic subsets (the sets `posSet R h` for
regular `h`), and the comparison is between the two functions `cM` before taking limits,
so it holds whatever value the limit `limUnder` takes.

## Proof

1. **Inner products.** `inner_eq_of_restrictedRoot_eq`: if
   `restrictedRoot a α = ι (restrictedRoot as β)` then `⟪α, ι y⟫ = ⟪β, y⟫` for every
   `y : as`, since `ι` preserves inner products and `⟪α, x⟫ = ⟪restrictedRoot a α, x⟫` on
   `a` (`inner_restrictedRoot_subtype`). A root with zero restricted root is orthogonal to
   `a` (`inner_eq_zero_of_restrictedRoot_eq_zero`).

2. **Chambers.** `coverSet ι Rs S` (resp. `baseSet ι R S`) is the set of roots of `Rs`
   (resp. `R`) matched by a root of `S`. From step 1 and the two directions of `hc`:
   `posSet R (ι y) = baseSet ι R (posSet Rs y)` (`posSet_map`) and
   `posSet Rs y = coverSet ι Rs (posSet R (ι y))` (`posSet_cover`). Regular points go to
   regular points (`isRegular_map`). Every chamber of `a` is the chamber of some `ι y` with
   `y` regular in `as` (`exists_isRegular`): take `y` the image under the adjoint of `ι` of
   a regular point `h`; then `⟪α, ι y⟫ = ⟪α, h⟫` for every `α ∈ R` (both sides vanish
   when the restricted root of `α` is zero, and otherwise they agree by the adjoint
   identity), so the positive sets coincide, and regularity of `y` follows from the
   `backward` direction. Hence `exists_of_mem_parabolics`.

3. **Simple roots and `θ`.** The restricted positive roots at `ι y` are the `ι`-images of
   those at `y` (`restrictedRoots_posSet`). Since `ι` is injective and additive, it
   preserves the property of being indecomposable as a sum of two positive restricted
   roots, so the simple roots correspond (`simpleRoots_eq_image`). The bijection between
   simple roots preserves the Gram matrix, hence the Gram volume
   (`gramVolume_comp_equiv`, which reindexes by an equivalence through
   `Matrix.det_submatrix_equiv_self`), and the product of the values of `Λ` on the simple
   roots becomes the product of the values of `Λ ∘ ι`. Thus
   `theta a (posSet R (ι y)) Λ = theta as (posSet Rs y) (Λ ∘ ι)`
   (`theta_eq_of_simpleRoots`, `theta_posSet`).

4. **The sums `cM`.** `cM_heightFamily_eq`: the maps `coverSet ι Rs` and `baseSet ι R`
   are mutually inverse bijections between `parabolics R a` and `parabolics Rs as`
   (steps 2), and the summands correspond by step 3 and the hypothesis on heights
   (`Finset.sum_nbij'`). Hence `cM R a (heightFamily a H) Λ =
   cM Rs as (heightFamily as Hs) (Λ ∘ ι)` for every `Λ`.

5. **Poles.** `weightRegular_eq_preimage`: `Λ` avoids the poles for `R` on `a` exactly
   when `Λ ∘ ι` avoids those for `Rs` on `as`, again by steps 2 and 3.

6. **Limits.** Let `ρ Λ = Λ ∘ ι`, a continuous linear map between the duals. With
   `σ Λs = Λs ∘ ι*` (`ι*` the adjoint) one has `ρ ∘ σ = id`, since `ι* ∘ ι = id` for an
   isometry (`adjoint_apply_self`). So `ρ` maps the neighbourhood filter of `0` onto the
   neighbourhood filter of `0`, and by step 5 it maps `𝓝[weightRegular R a] 0` onto
   `𝓝[weightRegular Rs as] 0` (`Filter.map_inf_principal_preimage`). By step 4,
   `cM R a (heightFamily a H) = cM Rs as (heightFamily as Hs) ∘ ρ`, so the two `limUnder`
   values are taken along the same filter of the same function, and `twistedWeight_eq`
   follows by unfolding `twistedWeight`.
