# Pulling back a line bundle along the absolute Frobenius

The module `Langlands.AbelianVariety.FrobeniusLineBundle` proves the standard fact that
the absolute Frobenius raises line bundles to the `p`-th power. Mumford uses it for the
Frobenius `π` of an abelian variety over `𝔽_q` in the form `π^* L ≅ L^q` (*Abelian
Varieties*, 2nd ed., 1974, §21, printed pp. 203–206).

```lean
theorem nonempty_pullback_iterateFrobenius_iso (X : Scheme.{u}) {p : ℕ} (hp : p.Prime)
    (hX : (p : Γ(X, ⊤)) = 0) (n : ℕ) (L : LineBundle X) :
    Nonempty ((Scheme.Modules.pullback (X.iterateFrobenius hp hX n)).obj L.obj ≅
      tensorPow L.obj (p ^ n))
```

Here `X.iterateFrobenius hp hX n` is the `p ^ n`-power absolute Frobenius of the
`WeilConjectures` package (`WeilConjectures.AlgebraicGeometry.AbsoluteFrobenius`). On the
underlying space it is the identity, and on sections it is `s ↦ s ^ (p ^ n)`. The
hypothesis `hX` says that `p = 0` on `X`. The theorem gives an isomorphism
`F^* L ≅ L^{⊗ p^n}` for every line bundle `L`.

## Proof

The proof follows the cocycle argument of
`Langlands.AlgebraicGeometry.Picard.nonempty_tensorPow_iso_of_finiteFieldExtension`
(module `Langlands.AlgebraicGeometry.Picard.FieldExtensionLineBundlePowers`), with the
Frobenius in place of a field extension.

1. Choose local frames `eₓ` of `L` on opens `Tₓ` covering `X`
   (`OpenImmersionIdeal.exists_isFrameOn_of_isLocallyFreeRankOne`). They give the transition
   cocycle `g = frameCocycle e he` and an isomorphism `φ` from `L` to the line bundle glued
   from `g` (`frameIso`).
2. Pullback of glued bundles is computed by `pullbackIso`: `F^*` of the bundle glued from
   `g` is the bundle glued from `pullbackCocycle F g`. As `F` is the identity on spaces and
   the `p ^ n`-th power on sections (`Scheme.iterateFrobenius_app_apply`), this cocycle is
   `g ^ (p ^ n)`.
3. The bundle glued from `g ^ m` is the `m`-th tensor power of the bundle glued from `g`
   (`powerIso`). Tensor powers respect `φ` (`tensorPowIso`).

The isomorphism is the composite of `F^* φ`, `pullbackIso`, the identification of
cocycles, `powerIso⁻¹` and `(tensorPowIso φ)⁻¹`.
