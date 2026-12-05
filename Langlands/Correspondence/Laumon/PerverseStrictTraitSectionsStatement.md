# Sections of 𝓗⁻¹ of a perverse complex over the strict trait at a finite point

The module `Langlands.Correspondence.Laumon.PerverseStrictTraitSectionsStatement` states two
propositions in the namespace `Langlands.Henniart.Laumon`. The first is a property of the
cohomology sheaf `𝓗⁻¹F` of a perverse complex at a finite point of the affine line. The second
says that this property implies `PerverseFiniteTraitVanishingDegreeStatement` (module
`Langlands.Correspondence.Laumon.FourierFiniteCyclesReductionStatement`). That statement is the
local calculation of Laumon (1987), (2.3.2), printed pp. 159–160. Both propositions use the same
universe `u`. The module states them and does not prove them.

## Setting

Fix a finite field `k`, a prime `ℓ ≠ char k`, a finite field `κ` over `k`, an element `a ∈ κ`, and
a bounded constructible `ℚ̄_ℓ`-complex `F` on the affine line `A = fourierLine k`, with
coefficients `Λ[ℓ] = Profinite.padicAlgClRingObj ℓ`. Let `G = 𝓗⁻¹F` be the cohomology of `F.obj`
in degree `−1` (`DerivedCategory.homologyFunctor _ (-1)`). It is a module object on the
pro-étale site of `A`.

The trait `finiteFourierTargetTrait k κ a : Spec (endRing κ) ⟶ A` is given by `x' ↦ a + t`, where
`endRing κ` consists of the power series in the separable closure of `κ(t)` in `κ((t))`. So
`Spec (endRing κ)` is the henselian trait of the `κ`-rational point `a` of `A_κ`, mapped to `A`
by the projection `A_κ ⟶ A`. Its residue field is `κ`, while the image closed point of `A` has
residue field `k(a)`; the two differ when `κ` is larger than `k(a)`, for example for `k = 𝔽₂`,
`κ = 𝔽₄` and `a = 0`. Its strict henselization is `Spec R` with `R = endStrictRing κ`, the
integral closure of `endRing κ` in the maximal unramified extension; the map
`Spec R ⟶ Spec (endRing κ)` is `Spec.map (CommRingCat.ofHom (endStrictRingHom κ))`. For every
`κ`, `Spec R` with its closed geometric point is the strict localization of `A` at the image
geometric point (`isPointedFourierStrictTarget_finiteFourierTargetTrait`, module
`Langlands.Correspondence.Laumon.FourierStrictTargetLocalization`). The geometric generic point of `Spec R` is
`g = fourierStrictGenericPoint κ : Spec K̄ ⟶ Spec R`, where `K̄ = endGenericClosure κ` is the
separable closure of the fraction field `endField κ` of `endRing κ`.

Write `p : Spec R ⟶ A` for the composite and `p^*G` for the pullback of module objects
`(p)^*⟦Λ[ℓ]⟧`. The global sections functor `condensedRingCoefficientSections` takes values in
`Γ(Λ[ℓ])`-modules. Apply it on `Spec R` to the unit `p^*G ⟶ g_* g^* p^*G` of the adjunction
`upperStarLowerStarAdjunction` for `g`. Up to the identification `Γ(Spec R, g_* M) ≅ Γ(Spec K̄, M)`
(`lowerStarCompCoefficientSectionsIso`), the result is the restriction of sections
`Γ(Spec R, p^*G) ⟶ Γ(Spec K̄, g^* p^*G)`. When `G` is constructible, it is the specialization
map `G_s̄ ⟶ G_η̄` from the stalk at the geometric closed point to the stalk at the geometric
generic point.

## Statements

- `PerverseStrictTraitSectionsInjectiveStatement`: if the Weil realization of `F` is perverse
  (`WeilComplex.IsCurvePerverse`, with `A` viewed over `Spec k`), then this restriction of
  sections is injective.

  The reason is the condition in `WeilComplex.IsCurvePerverseLower`: `𝓗⁻¹` of the Weil
  realization has no nonzero subsheaf with finite support. The kernel of the restriction map
  consists of the sections of `p^*G` over the strict henselization that vanish at the geometric
  generic point. Such sections are supported on the closed point, and the subsheaf of `G` that
  they generate has finite support.

- `PerverseFiniteTraitVanishingDegreeSectionsReductionStatement`: the implication from
  `PerverseStrictTraitSectionsInjectiveStatement` to `PerverseFiniteTraitVanishingDegreeStatement`.
  The conclusion says that, for perverse `F`, the cohomology `pointStalkCohomology` at the
  geometric special point `finiteFourierTargetPoint κ` of the vanishing cycles of the pulled-back
  complex, on the identity chart of `Spec (endRing κ)`, vanishes in every degree `n ≠ −1`.

## Mathematical background

In (2.3.1), printed p. 157, Laumon writes `K' = ℱ(K)` for the Fourier–Deligne transform on the
dual affine line `A'`, `U' ⊂ A'` for the open set where `K'` is lisse, and `F' = 𝓗⁻¹(K')|_{U'}`
for the resulting lisse sheaf. In (2.3.2), printed pp. 159–160, he restricts `K'` to the trait at
a point `s' ∈ A' ∖ U'` and uses the long exact cohomology sequence of the specialization triangle
`K'_s̄ ⟶ Ψ(K')_s̄ ⟶ Φ(K')_s̄ ⟶` there. Since `K'` is perverse, the sequence reduces to
`0 ⟶ 𝓗⁻¹(K'_s̄) ⟶ F'_η̄ ⟶ R⁻¹Φ(K') ⟶ 𝓗⁰(K'_s̄) ⟶ 0`, where `F'_η̄ = 𝓗⁻¹(K'_η̄)`.

The statements here apply the same argument to an arbitrary perverse `F` on `A`; write `F_T` for
its restriction to the trait `Spec (endRing κ)`. The other terms of the sequence for `F_T` vanish:
the special stalk has cohomology only in degrees `−1` and `0`, and the nearby stalk has the
cohomology of the geometric generic stalk, which lies only in degree `−1`. What remains is the
injectivity of the first map `𝓗⁻¹(F_{T,s̄}) ⟶ 𝓗⁻¹(F_{T,η̄})`, which Laumon does not spell out.

Over the strict henselization, the stalk at `s̄` of a complex is its derived sections over
`Spec R`, and the nearby stalk is the derived sections over `Spec K̄`. The first map is then
`𝓗⁻¹` of the derived restriction from `Spec R` to `Spec K̄`. Since `F` has no cohomology below
degree `−1`, that map is the restriction of sections of `𝓗⁻¹` in
`PerverseStrictTraitSectionsInjectiveStatement`. The implication
`PerverseFiniteTraitVanishingDegreeSectionsReductionStatement` combines this identification with
the long exact sequence.
