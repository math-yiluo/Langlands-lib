# A move on the items invariant for abstract data

Module `Langlands.Representation.NormalizedIntertwining.SegmentRunMoveGeneric`.

The general move of the module `EmbeddedImageTransfer` (`embeddedImage_transfer`), with the presentations of
`N(y, π₀)` and `N(τ y, π₀)` transported from a datum `D = y π₀` given up to equality, an
arbitrary family `M` of the blocks and a cleared identity relating `M` and a presentation `Y`
of `N(ρ, ·)` on `D` whose two scalar factors do not vanish at `t₀`.

## Declarations

- `move_generic`: let `X` and `Z` be restricted presentations of `N(y, π₀)` and `N(τ y, π₀)`,
  both regular at `t₀`. Suppose the numerators of `X` take values in the image of an injective
  map `E₁` (cast to `y π₀`) and the value of `X` at `t₀` maps onto that image. Suppose `M` is
  regular at `t₀` and `M.value(t₀)` is surjective, and the cleared identity
  `a · den_Y · E₂ ∘ M.num = b · den_M · Y.num ∘ E₁` holds with `a(t₀) ≠ 0` and `b(t₀) ≠ 0`.
  Then the numerators of `Z` take values in the image of `E₂`, and the value of `Z` at `t₀`
  maps onto that image. Both nonvanishing conditions are needed: with `a = b = 0` the cleared
  identity says nothing. In `embeddedImage_transfer`, `b(t₀) ≠ 0` gives the nonempty open set on
  which the inclusion is first proved, and both are used to rescale in the covering at `t₀`. The proof transports the data to `D` with
  `exists_restrictedPresentation_heq` and `exists_heq_target`, obtains the cocycle identity
  from `swap_hcoc_generic`, and applies `embeddedImage_transfer`.
