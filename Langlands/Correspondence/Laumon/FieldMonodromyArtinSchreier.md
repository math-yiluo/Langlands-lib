# Field monodromy of a pulled-back Artin–Schreier sheaf

Let `K` be a field with separable closure `Ω` and geometric point
`fieldGeometricPoint K Ω : Spec Ω̄ ⟶ Spec K`, `Ω̄ = AlgebraicClosure Ω`. This module computes the
field monodromy `fieldMonodromy ℓ K Ω G σ` (the action of `σ ∈ Gal(Ω/K)` on the stalk of a lisse
`ℓ`-adic sheaf `G` on `Spec K`) when the condensed model of `G` is a pullback `h'^* L_ψ` of the
Artin–Schreier sheaf along a morphism `h' : Spec K ⟶ 𝔸¹_k`, with `q = |k|` invertible in the
coefficients (as it is when `ℓ` differs from the characteristic of `k`): the stalk is a line, on which `σ`
acts by `ψ(−c)`, where `σ` moves a root of `u^q − u = h'` over the geometric point by `c`.
This is the description of the Galois action on `L_ψ` (Laumon (1987), (1.1.3), pp. 138–139),
read through the field monodromy of the Library. All declarations are in the namespace
`Langlands.Henniart.Laumon`.

The computation passes through the condensed model: the weil-conjectures theorem
`endTensorUnitRingEquiv_traceOrZero_galoisUpperStarEnd` identifies the trace of the Galois action
on the global sections of `x^* G` with the categorical trace of the Galois action on the stalk
of the condensed model, and the module
`Langlands.Correspondence.Laumon.CondensedArtinSchreierTrace` computes the latter for
`h'^* L_ψ`. A line follows from the trace of the identity, and the action from the trace on a
line.

## Field monodromy as a Galois action on global sections

Variables: `ℓ` prime, `K`, `Ω` fields with `IsSepClosure K Ω`, `G : LisseSheaf ℓ (Spec K)`,
`σ : Gal(Ω/K)`, and `fieldGaloisSpecIso σ : Spec Ω̄ ≅ Spec Ω̄` the automorphism induced by the
extension of `σ` to `Ω̄`.

- `fieldMonodromy_eq_galoisGlobalSections`: `fieldMonodromy ℓ K Ω G σ` is the linear map
  underlying `galoisGlobalSections (fieldGaloisSpecIso σ).hom (fieldGeometricPoint K Ω) _ G.obj`,
  the weil-conjectures Galois action on the global sections of the pullback of `G` to the
  geometric point. Proof: `fieldMonodromy_eq_resOver` writes field monodromy as restriction
  along `fieldGaloisSpecIso σ`; `galoisGlobalSections_eq`, `resOver_app` and
  `upperStarFactor_inv_app` unfold the Galois action into the same restriction.
- `trace_fieldMonodromy`: the trace of `fieldMonodromy ℓ K Ω G σ` equals
  `CondensedRing.endTensorUnitRingEquiv ℓ Ω̄ (traceOrZero T)`, where `T` is the Galois action
  `galoisUpperStarEnd` of `fieldGaloisSpecIso σ` on the stalk of the condensed model
  `adicSheafEquivCondensedMod` of `G`, formed with the isomorphism
  `CondensedRing.upperStarIsoIdOfIsSepClosed : σ^* ≅ 𝟭`. Proof: `G` is lisse, so its pullback to
  the geometric point is a finite biproduct of units
  (`IsAdicLisseSheaf.exists_upperStar_iso_biproduct_unit`); the weil-conjectures theorem
  `endTensorUnitRingEquiv_traceOrZero_galoisUpperStarEnd`, applied to the scalar `1`, with the
  unit condition `CondensedRing.upperStarIsoIdOfIsSepClosed_inv_app_tensorUnit`, gives the
  equality of traces, and the previous lemma identifies the Galois action on global sections
  with field monodromy.
- `upperStarIsoIdOfIsSepClosed_inv_app_regular`: for a separably closed field `Ω'` and
  `σ : Spec Ω' ⟶ Spec Ω'`, the inverse of `CondensedRing.upperStarIsoIdOfIsSepClosed` at the
  regular module, followed by `condensedRegularPullbackIso`, is the identity. Proof:
  `upperStarIso_inv_app_regular_of_tensorUnit` applied to
  `CondensedRing.upperStarIsoIdOfIsSepClosed_inv_app_tensorUnit`, with the coequalizers of
  abelian sheaves taken from that lemma's statement.

## Pulled-back Artin–Schreier sheaves

Additional variables: `k` a finite field with `q` elements, `q` invertible in `Γ(ℚ̲̄_ℓ)`,
`ψ : k → ℚ̄_ℓ` an additive character, `h' : Spec K ⟶ 𝔸¹_k`, an isomorphism
`α` from the condensed model of `G` to `h'^* L_ψ`, where `L_ψ` is `condensedArtinSchreierSheaf`
of `ψ` composed with the constant sections `Profinite.PadicAlgCl.constRingHom`, and a root
`w : Spec Ω̄ ⟶ 𝔸¹_k` of `u^q − u = h'` over the geometric point
(`w ≫ q = fieldGeometricPoint K Ω ≫ h'`, `q` the Artin–Schreier map). For `σ : Gal(Ω/K)` and
`c ∈ k`, the hypothesis `hc` states `fieldGaloisSpecIso σ ≫ w = w ≫ τ_c`, where
`τ_c : u ↦ u + c` is `Etale.artinSchreierTranslation k c`.

- `trace_fieldMonodromy_artinSchreier`: under `hc`, the trace of `fieldMonodromy ℓ K Ω G σ` is
  `ψ(−c)`. Proof: `trace_fieldMonodromy` and
  `endTensorUnitRingEquiv_traceOrZero_galoisUpperStarEnd_artinSchreier`, with the unit condition
  `upperStarIsoIdOfIsSepClosed_inv_app_regular`.
- `finrank_stalkSpace_artinSchreier`: the stalk `LisseMonodromy.StalkSpace` of `G` at the
  geometric point has dimension `1` over `ℚ̄_ℓ`. Proof: for `σ = 1` the automorphism
  `fieldGaloisSpecIso 1` is the identity, so `hc` holds with `c = 0`; the previous lemma gives
  `trace id = ψ(0) = 1`, and the trace of the identity is the dimension, which is therefore
  `1` since `ℚ̄_ℓ` has characteristic zero.
- `fieldMonodromy_artinSchreier`: under `hc`, `fieldMonodromy ℓ K Ω G σ = ψ(−c) • id`. Proof:
  every endomorphism of a line is a scalar `d • id`
  (`LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one`), whose trace is `d`; by
  `trace_fieldMonodromy_artinSchreier`, `d = ψ(−c)`.

## Instances

As in `Langlands.Correspondence.Laumon.CondensedArtinSchreierTrace`, the instances
`CategoryTheory.InternalAbelianSheafModule.comparison_essentiallySmall`,
`CategoryTheory.sfbRegularAbMonoidal`, `CategoryTheory.sfbRegularAbSymmetric` and
`AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullMonoidal` are removed in this
module.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
  de Weil*, Publ. Math. IHÉS 65 (1987), `laumon-1987-fourier-weil`, (1.1.3), pp. 138–139: the
  sheaf `L_ψ` and the Galois action on it.
- The Galois action on global sections, its comparison with the condensed model and the trace
  theorem are from the weil-conjectures library
  (`WeilConjectures.WeilSheaf.GaloisGlobalSectionsTransport`,
  `WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelGaloisTrace`,
  `WeilConjectures.TraceFormula.StalkFrobeniusOfId`).
