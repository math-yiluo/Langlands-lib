# The constant field of a proper smooth integral scheme

Module `Langlands.AlgebraicGeometry.CurveConstantField`, namespace `Langlands.AlgebraicGeometry`.

A proper smooth integral scheme `Z` over a field `k` need not be geometrically connected over
`k`: the field `κ = Γ(Z, 𝒪_Z)` may be a proper extension of `k`. This module constructs `κ` and
shows that `Z` is proper, smooth and geometrically connected over it. It also proves the
comparisons between invariants of `Z` computed over `k` and over a finite extension `κ`
through which the structure morphism factors. These comparisons let results stated for
geometrically connected curves be applied to an arbitrary proper smooth integral curve.

## Main results

* `smoothOfRelativeDimension_of_comp_specMap`: let `L/k` be a finite separable extension and
  `q : Z ⟶ Spec L` a morphism with `q ≫ Spec.map (k → L)` smooth of relative dimension `n`.
  Then `q` is smooth of relative dimension `n`.
* `isSeparable_of_isSeparableExtension`: a finite extension satisfying
  `Algebra.IsSeparableExtension` (every finitely generated subextension is separably generated)
  is separable algebraic (`Algebra.IsSeparable`).
* `exists_constantField k Z g n`: let `Z` be integral and `g : Z ⟶ Spec k` proper and smooth of
  relative dimension `n`. There are a field `κ` with a `k`-algebra structure and a morphism
  `q : Z ⟶ Spec κ` such that `κ/k` is finite and separable, `q ≫ Spec.map (k → κ) = g`, `q` is
  proper, smooth of relative dimension `n` and geometrically connected, and the map
  `κ → Γ(Z, 𝒪_Z)` induced by `q` is bijective.
* `residueFieldAlgebraMap_comp_specMap`, `degreeOver_comp_specMap`: for `q : Z ⟶ Spec κ` and a
  point `z`, the embedding `k → κ(z)` factors as `k → κ → κ(z)`, and
  `[κ(z) : k] = [κ : k] · [κ(z) : κ]` (`AlgebraicGeometry.Scheme.Hom.degreeOver`).
* `globalSectionsRingHom_eq_comp`, `isScalarTower_H`, `finrankH_eq_finrank_mul`,
  `eulerChar_eq_finrank_mul`: for `Z` over `Spec k` and `Spec κ` with
  `(Z ↘ Spec κ) ≫ Spec.map (k → κ) = Z ↘ Spec k` and a sheaf of modules `M`, the `k`-structure
  on `H^n(Z, M)` is restricted from its `κ`-structure. Hence
  `dim_k H^n(Z, M) = [κ : k] · dim_κ H^n(Z, M)` and `χ_k(Z, M) = [κ : k] · χ_κ(Z, M)`, where
  `χ` is `Scheme.Modules.eulerChar`.
* `isFinite_specMap_algebraMap`: `Spec κ ⟶ Spec k` is finite for a finite extension.
* `pointCount_comp_specMap`: let `k` be finite, `κ/k` finite of degree `d` and `q : Z ⟶ Spec κ`
  quasi-compact and locally of finite type. For `n ≠ 0`, the number of points of `Z` over the
  degree `n` extension of `k` is `d · N_{n/d}(Z/κ)` if `d ∣ n` and `0` otherwise
  (`AlgebraicGeometry.Scheme.Hom.pointCount`).
* `zetaSeries_comp_specMap`: in the same setting, `Z(Z/k, T) = Z(Z/κ, T^d)`, where `Z/k` is `Z`
  regarded over `k` through the composite `q ≫ Spec.map (k → κ) : Z → Spec κ → Spec k`
  (`AlgebraicGeometry.Scheme.Hom.zetaSeries`, `PowerSeries.expand`).

## Proofs

*Smoothness over `L`.* Write `a : Spec L ⟶ Spec k`, which is étale because `L/k` is finite
separable (`Algebra.Etale.of_finite_of_isSeparable`). The graph `γ = (𝟙, q) : Z ⟶ Z ×_k L` is a
section of the first projection, which is étale as a base change of `a`. So `γ` is étale
(`Etale.of_comp`) and a monomorphism, hence an open immersion
(`IsOpenImmersion.of_flat_of_mono`). Then `q = γ ≫ pr₂`, and `pr₂ : Z ×_k L ⟶ Spec L` is a base
change of `g`, hence smooth of relative dimension `n`. An open immersion is smooth of relative
dimension `0`, and `0 + n = n`.

*Constant field.* The scheme `Z` is proper and geometrically reduced over `k` (smooth implies
geometrically reduced). So `Γ(Z, 𝒪_Z)` is a field (`Scheme.isField_globalSections_of_universallyClosed`)
that is finite over `k` (`Scheme.finite_globalSectionsRingHom_of_isProper`) and separable over
`k` (`proper_geometricallyReduced_globalSections_isSeparable`, converted with
`isSeparable_of_isSeparableExtension`). Take `κ = Γ(Z, 𝒪_Z)` and `q = Z.toSpecΓ`. The
factorization `q ≫ Spec.map (k → κ) = g` is naturality of `toSpecΓ`. Properness and geometric
connectedness of `q` come from the Stein factorization of `g` through the affine scheme
`Spec Γ(Z, 𝒪_Z)` (`Scheme.Hom.steinFactorization_affine`). Smoothness of `q` is the first result.
The map `κ → Γ(Z, 𝒪_Z)` is the identity (`Scheme.toSpecΓ_appTop`).

*Towers.* The residue field embedding identity follows from `Scheme.Hom.specMap_residueFieldAlgebraMap`
and injectivity of `Spec.map`. With it, `k → κ → κ(z)` is a scalar tower and
`Module.finrank_mul_finrank` gives the degree formula. For cohomology, the scalar actions on
`H^n(Z, M)` are through `Scheme.globalSectionsRingHom` (`Scheme.Modules.smul_H_eq_globalSectionsRingHom_smul`).
The ring map `k → Γ(Z, 𝒪_Z)` is `k → κ → Γ(Z, 𝒪_Z)` (naturality of `Scheme.ΓSpecIso`), which gives
the scalar tower. `Module.finrank_mul_finrank` then gives the dimension formula, and the Euler
characteristic formula follows termwise (`mul_finsum`).

*Point counts.* `Scheme.Hom.pointCount_eq_sum` writes `N_n(Z/k)` as the sum of `[κ(z) : k]`
over the points `z` with finite residue field whose degree divides `n`. By the degree formula
`[κ(z) : k] = d [κ(z) : κ]`, so only `d ∣ n` contributes, and then the sum is `d` times the
corresponding sum for `N_{n/d}(Z/κ)`. The zeta function is `exp(Σ_{n ≥ 1} N_n T^n / n)`
(`Scheme.Hom.zetaSeries`). The point count formula gives
`Σ_n N_n(Z/k) T^n / n = Σ_m N_m(Z/κ) T^{dm} / m`, the expansion `T ↦ T^d` of the series for `κ`,
and expansion commutes with substitution into `exp` (`PowerSeries.expand_subst`).

## Provenance

These are standard facts about the field of constants of a proper variety, here proved for
`Γ(Z, 𝒪_Z)` from the WeilConjectures results named above. The formula
`Z(Z/k, T) = Z(Z/κ, T^{[κ:k]})` is the zeta-function formula for the composite
`Z → Spec κ → Spec k`, derived here from point counts. No source text is followed.

## Axioms

Every theorem of this module is used in the proof of
`Langlands.Henniart.Laumon.finitePushforwardRiemannHurwitz` (module
`Langlands.Correspondence.Laumon.FinitePushforwardRiemannHurwitzProof`), and `#print axioms` for
that theorem, checked in the pinned environment, lists only `propext`, `Classical.choice` and
`Quot.sound`.
