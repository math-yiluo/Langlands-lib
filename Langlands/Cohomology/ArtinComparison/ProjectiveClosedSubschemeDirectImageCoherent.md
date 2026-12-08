# Holomorphic vector bundles on closed subschemes of projective space, extended by zero, are coherent

Module `Langlands.Cohomology.ArtinComparison.ProjectiveClosedSubschemeDirectImageCoherent`,
namespace `Langlands.Cohomology.ArtinComparison`. The module states the proposition
`ProjectiveClosedSubschemeDirectImageCoherentStatement` and does not prove it. It imports
`Langlands.Cohomology.ArtinComparison.ProjectiveSpaceAnalyticCoherentQuotient`.

## Statement

For `n : ℕ` write `ℙⁿ` for `complexProjectiveSpace n complexBasePoint`, projective space over
`Spec ℂ` as an object of `Over (Spec (.of ℂ))`. Let `X` be a scheme over `Spec ℂ` with `X.left`
reduced (`IsReduced X.left`), and let `i : X ⟶ ℙⁿ` be a morphism over `Spec ℂ` whose underlying
morphism of schemes is a closed immersion (`IsClosedImmersion i.left`). Let `M` be a sheaf of
modules over `complexHolomorphicRings X`, the holomorphic functions on the complex points
`X(ℂ)`, that is finite locally free (`IsFiniteLocallyFreeModule M`). Then the direct image
`(complexModulePushforward i).obj M` is a coherent sheaf of modules over
`complexHolomorphicRings ℙⁿ` (`SheafOfModules.IsCoherent`, module
`StacksFrontier.Algebra.Category.ModuleCat.Sheaf.CoherentFinitePresentation`).

```lean
def ProjectiveClosedSubschemeDirectImageCoherentStatement : Prop :=
  ∀ (n : ℕ) (X : Over (Spec (.of ℂ))) [IsReduced X.left]
    (i : X ⟶ complexProjectiveSpace n complexBasePoint), IsClosedImmersion i.left →
    ∀ M : SheafOfModules.{0} (complexHolomorphicRings X), IsFiniteLocallyFreeModule M →
      ((complexModulePushforward i).obj M).IsCoherent
```

`complexModulePushforward i` (module `Langlands.Cohomology.ArtinComparison.ComplexModuleMorphisms`)
is Mathlib's `SheafOfModules.pushforward` along the continuous map of complex points
`complexPointMap i : X(ℂ) ⟶ ℙⁿ(ℂ)`, with scalars restricted along `complexHolomorphicRingMap i`,
which pulls a holomorphic function back to `X(ℂ)`. Since `X(ℂ)` is a closed subset of `ℙⁿ(ℂ)`,
this direct image is the extension of `M` by zero outside `X(ℂ)`, viewed as a module over the
holomorphic functions on `ℙⁿ(ℂ)`.

The sheaf `complexHolomorphicRings X` is a sheaf of functions on `X(ℂ)`, so it is the structure
sheaf of the reduced complex space underlying `X(ℂ)`.

## Relation to the source

J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst. Fourier 6 (1956);
literature ID `serre-1956-gaga`. Printed page `p` is PDF page `p + 1`.

n° 15 (printed p. 23), in the reduction of Théorème 3 to projective space: for an algebraic
subvariety `Y` of `X = P_r(ℂ)` and a coherent analytic sheaf `M` on `Y^h`, the sheaf obtained by
extending `M` by `0` outside `Y^h` is a coherent analytic sheaf on `X^h`. The proposition is the
case where `M` is locally free of finite rank. Two routes lead to it.

- The structure sheaf of `Y^h` is the quotient of that of `X^h` by the ideal of holomorphic
  germs vanishing on `Y^h`, which is coherent by H. Cartan's theorem on the coherence of the
  ideal sheaf of an analytic subset (together with Oka's coherence theorem for the sheaf of
  holomorphic functions). A module over this quotient is coherent over `X^h` exactly when it is
  coherent over `Y^h`, and a finite locally free module is coherent over `Y^h`.
- For reduced `Y`, the ideal of holomorphic germs vanishing on `Y^h` is the analytification
  `I^h` of the ideal sheaf `I` of `Y` in `P_r`, a coherent analytic sheaf by Oka's theorem since
  `I` is of finite presentation; this is where the hypothesis `IsReduced X.left` enters.
