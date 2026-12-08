# The direct-image comparison through the unit of the analytic pullback

For a morphism `f : X ⟶ Y` of schemes over `Spec ℂ` and a module `F` on `X`, this module
gives a sufficient condition for the component of `complexModuleDirectImageComparison f` at `F`
to be invertible. The condition involves two adjunctions: inverse and direct image of modules
along the scheme morphism (`Scheme.Modules.pullbackPushforwardAdjunction f.left`), and inverse
and direct image along the map of complex points (`complexModulePullbackPushforwardAdjunction f`).

## A component of a mate

`isIso_mateEquiv_app` is a statement about Mathlib's `mateEquiv`. Take adjunctions
`L₁ ⊣ R₁` and `L₂ ⊣ R₂` and an invertible square `α : G ⋙ L₂ ⟶ L₁ ⋙ H`. The component at `b`
of the mate `R₁ ⋙ G ⟶ H ⋙ R₂` is the composite of three maps:

- the unit of `L₂ ⊣ R₂` at `G (R₁ b)`;
- `R₂` applied to the component of `α` at `R₁ b`;
- `R₂ H` applied to the counit of `L₁ ⊣ R₁` at `b`.

So the component is invertible when the counit of the first adjunction at `b` and the unit of
the second adjunction at `G (R₁ b)` are invertible. The proof unfolds `mateEquiv_apply` and
finds the three invertible factors by instance search.

## The comparison as a mate of pullback squares

`complexModuleDirectImageComparison f` is defined in `ComplexModuleMorphisms` as the inverse
mate, for the analytification adjunctions of `X` and `Y`, of the square of direct images
`complexModuleDirectImageSquareIso f`. Mathlib's `iterated_mateEquiv_conjugateEquiv_symm`
transposes this description. `complexModuleDirectImageComparison_eq_mateEquiv` states that the
comparison is the mate, for the two inverse/direct image adjunctions along `f`, of the conjugate
of `complexModuleDirectImageSquareIso f`. That conjugate is a square of inverse images, with
components `fᵃⁿ^* (Gᵃⁿ) ⟶ (f^* G)ᵃⁿ` for modules `G` on `Y`, and it is invertible.

## The criterion

`isIso_complexModuleDirectImageComparison_app` combines the two results. The component at `F`
is invertible if two maps are invertible:

- the counit `f^* f_* F ⟶ F`;
- the unit `(f_* F)ᵃⁿ ⟶ fᵃⁿ_* fᵃⁿ^* (f_* F)ᵃⁿ` of the inverse/direct image adjunction on
  complex points.

For a closed immersion the first holds because direct image of modules is fully faithful
(Stacks, Tag 08KS). Direct image along the complex points of a closed immersion is fully
faithful too (`ComplexClosedQuotient`), so the second holds when the analytification of `f_* F`
is isomorphic to a direct image from the complex points of `X`.
