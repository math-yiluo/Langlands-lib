# The generic fibre of a finite morphism of integral schemes

Module `Langlands.Correspondence.Laumon.FiniteGenericFibre`, namespace
`Langlands.Henniart.Laumon`.

## Statements

Let `X`, `Y` be integral schemes, `η_X = X.fromSpecStalk (genericPoint X) : Spec K(X) → X` and
similarly `η_Y`, where `K(X) = X.functionField` is the stalk at the generic point.

- `weaklyEtale_fromSpecStalk_genericPoint X`: `η_X` is weakly étale.
- `isPullback_specMap_functionFieldMap f hgen`: for a finite morphism `f : Y ⟶ X` with
  `f (genericPoint Y) = genericPoint X` (`hgen`), the square

  ```
  Spec K(Y) ──Spec(f^♯)──> Spec K(X)
      │                        │
      η_Y                      η_X
      v                        v
      Y ─────────f───────────> X
  ```

  is cartesian, where `f^♯ = f.functionFieldMap hgen : K(X) → K(Y)` (weil-conjectures's
  `Scheme.Hom.functionFieldMap`). The fibre of `f` over the generic point is `Spec K(Y)`.
- `genericFibreLowerStarIso ℓ f hgen G`: for such `f` and an `ℓ`-adic sheaf `G` on `Y`,
  `η_X^* f_* G ≅ Spec(f^♯)_* η_Y^* G` (weakly étale base change, weil-conjectures's
  `ProEtale.isIso_adicBaseChangeMap_of_isPullback`).

The formulation and the proofs are derived from the definitions of Mathlib and
weil-conjectures. Raynaud, Séminaire Bourbaki 286 (`raynaud-1965-bourbaki-286-euler-poincare`),
§4, proof of Lemme 2 (printed p. 134), treats only a special case. There `C' → C` is the
normalization of a curve in a finite Galois extension `K' / K` and `A'` is a constant finite sheaf
killed by `ℓ`. For `A = f_* A'`, Raynaud states that the restriction `A_η` of `A` to the generic
point `η` of `C` is defined by the induced bimodule `A_η̄ = Hom(Gal(K'/K), M')`. Here `M'` is the
stalk of `A'` at a geometric generic point of `C'`, and Raynaud writes `G` for `Gal(K'/K)`.
The isomorphism `genericFibreLowerStarIso` holds for every finite `f` as above and every `ℓ`-adic
sheaf `G` on `Y`. It is proved by weakly étale base change along the cartesian generic fibre.

## Proofs

- Weak étaleness: over an affine open `W` containing the generic point, `η_X` is
  `Spec(Γ(X, W) → K(X))` followed by the open immersion `Spec Γ(X, W) → X`
  (`IsAffineOpen.fromSpecStalk_eq_fromSpecStalk`); `K(X)` is the fraction field of `Γ(X, W)`
  (`functionField_isFractionRing_of_isAffineOpen`), a localization, and localizations are weakly
  étale (`Algebra.WeaklyEtale.of_isLocalization`, weil-conjectures's `WeaklyEtale.Spec_iff`).
- The cartesian square: choose an affine open `W` of `X` containing the generic point; then
  `f⁻¹ W` is affine and contains the generic point of `Y`. Write `A = Γ(X, W)`,
  `B = Γ(Y, f⁻¹ W)` and `φ = f.appLE W (f⁻¹ W) : A → B`.
  1. The square of `Spec φ`, the two open immersions `Spec A → X`, `Spec B → Y` and `f` is
     cartesian (`IsOpenImmersion.isPullback`; the preimage of `W` is `f⁻¹ W`).
  2. The square of rings `A → K(X)`, `A → B`, `B → K(Y)`, `K(X) → K(Y)` commutes
     (`germ_stalkSpecializes`, `Scheme.Hom.germ_stalkMap_apply`). Since `K(X) → K(Y)` and
     `A → K(X)` are injective, so is `φ`. `B` is finite over `A` (`Scheme.Hom.finite_app`),
     hence integral, so every nonzero `b ∈ B` divides the image of a nonzero element of `A`
     (the ideal `(b)` has nonzero contraction, `Ideal.under_ne_bot_of_integral_mem`). Therefore
     the localization of `B` at the image of `A ∖ {0}` is the localization at all nonzero
     elements (`IsLocalization.iff_of_le_of_exists_dvd`), that is `K(Y)`, and the square of
     rings is a pushout (`CommRingCat.isPushout_of_isLocalization`). Its image under `Spec` is
     cartesian (`isPullback_SpecMap_of_isPushout`).
  3. Pasting the two squares, and identifying the composites with `η_X`, `η_Y`
     (`IsAffineOpen.fromSpecStalk_eq_fromSpecStalk`), gives the square of the statement.
- The base change isomorphism is the base change map of the cartesian square, invertible since
  `η_X` and `η_Y` are weakly étale.
