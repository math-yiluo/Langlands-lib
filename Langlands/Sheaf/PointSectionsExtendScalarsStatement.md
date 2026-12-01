# Sections over a separably closed point commute with extension of scalars to `ℚ̄_ℓ`

The module `Langlands.Sheaf.PointSectionsExtendScalarsStatement` defines one proposition,
`Langlands.Sheaf.PointSectionsExtendScalarsStatement`. It states the proposition and does not
prove it.

## Notation

`ℓ` is a prime, `k` a separably closed field, `s = Spec k`, and `E` a finite extension of `ℚ_ℓ`
inside `ℚ̄_ℓ` (`PadicAlgCl.FiniteIntermediateField ℓ`) with ring of integers `𝒪_E`. The objects
below are those of weil-conjectures, module
`WeilConjectures.TraceFormula.PointFiberFunctorIntegral`, namespace
`AlgebraicGeometry.ProEtale.CondensedRing`.

- `PointModIntegral ℓ k E` is the abelian category `Mod_{𝒪̲_E,s}` of module objects, in the
  abelian sheaves on the pro-étale site of `s`, over the condensed ring
  `𝒪̲_E,s = condensedRingObj (Profinite.padicIntegersRingObj ℓ E.1) s`. Its unit is the regular
  module `𝒪̲_E,s`.
- `pointSectionsIntegral ℓ k E` is `Γ(s, -) = Hom(𝒪̲_E,s, -)`, valued in modules over (a copy in
  universe `u + 1` of) `𝒪_E`; `pointSections ℓ k` is the same functor `Hom(ℚ̲̄_ℓ,s, -)` on
  `ℚ̲̄_ℓ,s`-modules, valued in `ℚ̄_ℓ`-modules.
- `pointModExtendScalars ℓ k E` is the extension of scalars `ℚ̄_ℓ ⊗_{𝒪_E} -` of module objects
  along `𝒪̲_E,s ⟶ E̲_s ⟶ ℚ̲̄_ℓ,s`.
- `pointSectionsExtendScalarsComparison ℓ k E` is the natural transformation
  `ℚ̄_ℓ ⊗_{𝒪_E} Γ(s, M) ⟶ Γ(s, ℚ̄_ℓ ⊗_{𝒪_E} M)`, `b ⊗ m ↦ b • (e⁻¹ ≫ (ℚ̄_ℓ ⊗ m))`, where
  `m : 𝒪̲_E,s ⟶ M` is a section and `e : ℚ̄_ℓ ⊗_{𝒪_E} 𝒪̲_E,s ≅ ℚ̲̄_ℓ,s` the identification of the
  units (`pointModExtendScalarsUnitIso`).

## The proposition

`PointSectionsExtendScalarsStatement` (in universe `u`): for every prime `ℓ`, every separably
closed field `k : Type u`, every `E` and every `𝒪̲_E,s`-module object `M`, the component of
`pointSectionsExtendScalarsComparison ℓ k E` at `M` is an isomorphism of `ℚ̄_ℓ`-modules.

No finiteness is assumed of `M`. For finitely presented `M` weil-conjectures proves the
isomorphism (`isIso_pointSectionsExtendScalarsComparison_app`): both sides are `ℚ̄_ℓ` at the unit,
and both are right exact. That argument uses a finite presentation of `M` by copies of the unit,
which the proposition does not assume.

## Provenance

This is derived content: the stalk at a geometric point of an extension of scalars is the
extension of scalars of the stalk. The reason it holds on `s_proét`:

- Every pro-étale cover of the final object `s` has a section: a nonempty weakly étale
  `k`-scheme has a `k`-point (weil-conjectures,
  `AlgebraicGeometry.exists_comp_eq_id_of_weaklyEtale_of_isSepClosed`; the same fact gives
  `AlgebraicGeometry.Scheme.ProEt.isWeaklyContractible_self`). Hence every covering sieve of `s`
  is the maximal sieve, and the sections over `s` of the sheafification of a presheaf are the
  sections over `s` of the presheaf.
- Colimits and the tensor product of abelian sheaves are sheafifications of the corresponding
  presheaf constructions. So `Γ(s, -)` commutes with all colimits and with tensor products, and
  `ℚ̄_ℓ ⊗_{𝒪_E} M`, a coequalizer of tensor products, has sections
  `Γ(s, ℚ̲̄_ℓ,s) ⊗_{Γ(s, 𝒪̲_E,s)} Γ(s, M) = ℚ̄_ℓ ⊗_{𝒪_E} Γ(s, M)`.

Use: over the geometric point `s`, the cohomology sheaves of the stalk of a `ℚ̄_ℓ`-complex
`ℚ̄_ℓ ⊗ K₀` are `ℚ̄_ℓ ⊗_{𝒪_E}` the cohomology sheaves of the stalk of `K₀`. The proposition
identifies their sections, so the rational stalk cohomology is spanned over `ℚ̄_ℓ` by the image of
the integral stalk cohomology. The integral stalk need not be finitely presented, so the
finitely presented case does not suffice there.
