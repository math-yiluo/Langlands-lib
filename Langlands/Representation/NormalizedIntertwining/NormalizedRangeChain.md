# Images of normalized operators through a chain of factorizations

The module `Langlands.Representation.NormalizedIntertwining.NormalizedRangeChain` compares
images of normalized intertwining operators `N(σ, π, s)` (module `Basic`) whose permutations
factor through a common one. It serves the comparison of images in the segment diagrams of
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (Ann. Sci. ÉNS 22, 1989), §I.11,
where the image of one composite is shown to lie in the image of another by passing through a
square-integrable block. The statements are elementary consequences of the cocycle relation
(MW §I.1) and are not taken literally from that source.

## Declarations

- `normalizedValue_comp`: assume `NormalizedCocycleStatement` and that every block of `π` is
  irreducible and admissible. Let `A₁`, `A₂`, `A₃` be values of `N(σ, π, s)`,
  `N(σ', σπ, σs)` and `N(σ'σ, π, s)` (in the sense of `IsNormalizedValue`). Then
  `A₃ = A₂ ∘ A₁`. The proof unfolds the three values into polynomial presentations that are
  regular at the point and applies `value_eq_comp_of_normalized` (module
  `NormalizedComposition`).
- `IsNormalizedHolomorphicAt.exists_value`: a normalized operator holomorphic at `s` has a
  value at `s`, namely the value at `s` of a presentation regular there.
- `normalized_range_le_of_chain`: assume `NormalizedCocycleStatement` and that every block
  of `Z` is irreducible and admissible. Let `μ`, `α`, `β`, `γ` be permutations, put
  `y₁ = αμ`, and suppose the following normalized operators are holomorphic:
  `N(α, μZ, μz)`, `N(γβ, y₁Z, y₁z)`, `N(β, y₁Z, y₁z)`, `N(γ, βy₁Z, βy₁z)` and
  `N(βy₁, Z, z)`. Suppose further that for all values `A` of `N(β, y₁Z, y₁z)` and `A'` of
  `N(βy₁, Z, z)`, every `A f` equals some `A' g`. Then for values `Y₂` of
  `N(γβα, μZ, μz)` and `Y₃` of `N(γβαμ, Z, z)`, every `Y₂ f` equals some `Y₃ g`: the image
  of `Y₂` lies in the image of `Y₃`.

  The proof takes values `Aα`, `Aγβ`, `Aβ`, `Aγ`, `Aβy` of the five holomorphic operators
  and applies `normalizedValue_comp` three times:
  `Y₂ = Aγβ ∘ Aα`, `Aγβ = Aγ ∘ Aβ` and `Y₃ = Aγ ∘ Aβy`. Given `f`, the hypothesis on images
  gives `g` with `Aβy g = Aβ (Aα f)`, and then `Y₃ g = Aγ (Aβy g) = Aγ (Aβ (Aα f)) = Y₂ f`.

The image hypothesis is stated pointwise (every `A f` is some `A' g`) rather than as an
equality or inclusion of subrepresentations, so that it applies directly to the conclusions
about square-integrable segments, which are stated the same way.
