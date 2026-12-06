# Naturality of the strict kernel identification

Module `Langlands.Correspondence.Laumon.LocalFourierStrictKernelNaturality`. It imports
`LocalFourierOriginNaturalityLemmas`.

## Setting

Fix a finite field `k`, a prime `ℓ ≠ char k`, an additive character `ψ`, a phase
`φ : LocalFourierPhase` and a kernel identification `bc : LocalFourierKernelIdentification ℓ ψ φ`.
This is a natural isomorphism between the global shifted kernel of `K`, pulled back along the global
chart map `localFourierGlobalChartMap k φ`, and `TK(SR(K)[-1])[2]`. Here `SR` is the source
restriction `localFourierSourceRestriction ℓ φ` and `TK` is the strict local kernel
`localFourierTraitKernel ℓ ψ φ` (module `LocalFourierComparison`). For a map
`d : SR(K)[-1] ⟶ Y`, the definition `localFourierStrictKernelIso ℓ ψ φ bc K d` maps the strict
global kernel pulled back along the strict chart map to the shifted strict local kernel of `Y`. It
is the composite of the two pullback comparisons
`leftDerivedUpperStarCompOfEq` and `leftDerivedUpperStarComp`, the pullback of
`bc_K ≫ TK(d)[2]`, and the shift isomorphism of the pullback along the strict chart projection.

## Result

`localFourierStrictKernelIso_naturality`: let `g : K₁ ⟶ K₂` and `y : Y₁ ⟶ Y₂`, and let
`dᵢ : SR(Kᵢ)[-1] ⟶ Yᵢ` satisfy `SR(g)[-1] ≫ d₂ = d₁ ≫ y`. Then

```
L(sm)^*(L(pg)^*(GK(g))) ≫ localFourierStrictKernelIso ℓ ψ φ bc K₂ d₂
  = localFourierStrictKernelIso ℓ ψ φ bc K₁ d₁ ≫ (L(pl)^*(TK(y)))[2],
```

where `GK = localFourierGlobalKernelFunctor ℓ ψ φ`, `sm` is the strict chart map, and `pg` and `pl`
are the strict chart projections of the global chart and of the local chart. The statement holds
for every phase `φ`.

## Proof

After unfolding `localFourierStrictKernelIso`, the statement is the pasting of four commutative
squares (`comp₄_naturality`):

1. the naturality of the inverse of `leftDerivedUpperStarCompOfEq` for
   `strictChartMap_projection`;
2. the naturality of `leftDerivedUpperStarComp` for the strict chart projection and the global
   chart map;
3. `kernelIdentification_square`, applied to `bc` and the hypothesis on `d₁, d₂`;
4. the naturality of the shift isomorphism of the pullback along the strict chart projection
   (`Functor.commShiftIso_hom_naturality`).
