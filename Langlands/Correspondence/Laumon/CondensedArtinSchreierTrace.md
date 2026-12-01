# The trace of the Galois action on a stalk of a pulled-back Artin–Schreier sheaf

This module specializes the Galois eigenvalue of the module
`Langlands.Correspondence.Laumon.CondensedArtinSchreierGalois` to the condensed coefficient ring
`ℚ̲̄_ℓ = Profinite.padicAlgClRingObj ℓ` and a separably closed point, and expresses it as a
categorical trace. Under the identification `End (𝟙_) ≅ ℚ̄_ℓ` on the spectrum of a separably
closed field (`CondensedRing.endTensorUnitRingEquiv`), the trace of the Galois action on the
stalk of a pullback `h'^* L_ψ` of the Artin–Schreier sheaf is `ψ(−c)`, where the automorphism
moves a root of `u^q − u = x ≫ h'` by `c`; as in that module, `q` is invertible in the
coefficients and the trivialization `σ^* ≅ 𝟭` defining the action is normalized on the regular
module. This is the rank-one case of the description of the
Galois action on the stalks of `L_ψ` (Laumon (1987), (1.1.3), pp. 138–139), stated as a trace
so that it can be compared with the Galois action of the `ℓ`-adic model through the weil-conjectures
theorem `endTensorUnitRingEquiv_traceOrZero_galoisUpperStarEnd`. All declarations are in the
namespace `Langlands.Henniart.Laumon`.

## Trace of an endomorphism conjugate to a scalar

`traceOrZero_eq_of_conj_tensorUnit`: in a braided preadditive monoidal category, if
`Θ : V ≅ 𝟙_` and `Θ⁻¹ ≫ T ≫ Θ = t` for an endomorphism `t` of the unit, then
`traceOrZero T = t`. Proof: `traceOrZero_conj` moves the trace across `Θ`, and the trace of an
endomorphism of the unit (with the unit as its own dual) is the endomorphism itself
(`trace_tensorUnit`).

## Naturality of the Galois action

`galoisUpperStarEnd_id_comp_map`: for a morphism `α : M ⟶ M'` of module objects over
`ℚ̲̄_ℓ,X`, the Galois actions `galoisUpperStarEnd σ x h τ M (𝟙 M)` on `x^* M` and on `x^* M'`
commute with `x^* α`. Proof: naturality of `τ⁻¹`, of the inverse composition isomorphism
`(σ ≫ x)^* ≅ x^* ⋙ σ^*` and of the transport along `h : σ ≫ x = x`.

## The unit condition at the regular module

`upperStarIso_inv_app_regular_of_tensorUnit`: for `σ : P ⟶ P` and `τ : σ^* ≅ 𝟭` whose inverse
at the unit is the unit comparison `ε` of `σ^*`, the inverse of `τ` at the regular module
followed by the comparison `σ^* Λ ≅ Λ` of regular modules (`condensedRegularPullbackIso`) is the
identity. The unit of module objects is the regular module and `condensedRegularPullbackIso` is
the inverse of `ε`, so the statement is `hτ` composed with `ε⁻¹`. The monoidal structure of
module objects depends on a choice of coequalizers of abelian sheaves; the lemma takes this
choice as an explicit argument `p`, so that a hypothesis `hτ` stated with any choice applies.
This is how the weil-conjectures lemma
`CondensedRing.upperStarIsoIdOfIsSepClosed_inv_app_tensorUnit`, stated with the coequalizers
`Sheaf.instHasColimitsOfShape`, is used in
`Langlands.Correspondence.Laumon.FieldMonodromyArtinSchreier`.

## The trace of the Galois action

`endTensorUnitRingEquiv_traceOrZero_galoisUpperStarEnd_artinSchreier`. Hypotheses:

- `k` a finite field with `q` elements, `q` invertible in `Γ(ℚ̲̄_ℓ)`, and
  `ψ : k → ℚ̄_ℓ` an additive character; `L_ψ` is `condensedArtinSchreierSheaf` for the
  character `ψ` composed with the constant sections `ℚ̄_ℓ → Γ(ℚ̲̄_ℓ)`
  (`Profinite.PadicAlgCl.constRingHom`);
- `Ω` a separably closed field, `σ : Spec Ω ⟶ Spec Ω`, `x : Spec Ω ⟶ X'` with `σ ≫ x = x`;
- `τ : σ^* ≅ 𝟭` such that `τ⁻¹` at the regular module followed by `condensedRegularPullbackIso`
  is the identity (`hτ`; it follows from the unit condition of
  `endTensorUnitRingEquiv_traceOrZero_galoisUpperStarEnd` by
  `upperStarIso_inv_app_regular_of_tensorUnit`);
- `h' : X' ⟶ 𝔸¹_k`, a root `w : Spec Ω ⟶ 𝔸¹_k` of `u^q − u = x ≫ h'`, and `c ∈ k` with
  `σ ≫ w = w ≫ τ_c`, where `τ_c : u ↦ u + c` is `Etale.artinSchreierTranslation k c`;
- a module object `M` over `ℚ̲̄_ℓ,X'` with an isomorphism `α : M ≅ h'^* L_ψ`.

Conclusion: `endTensorUnitRingEquiv ℓ Ω (traceOrZero (galoisUpperStarEnd σ x h τ M (𝟙 M))) =
ψ(−c)`.

Proof. Let `Θ : x^* M ≅ 𝟙_` be `x^* α` followed by the pulled-back stalk chart of the root
`w` (`condensedArtinSchreierPullbackChart`, an isomorphism since `q` is invertible). The
hypothesis `hτ` is the unit condition of `condensedArtinSchreierGalois_comp_chart`, so the
Galois action on `x^* h'^* L_ψ` followed by the chart is `ψ(−c)` times the chart. With the naturality lemma this shows
`Θ⁻¹ ≫ T ≫ Θ` is the scalar `ψ(−c)` on the regular module, which `Mod.regularEndRingHom_eq_smul`
writes as the endomorphism `Mod.regularEndRingHom` of the constant section `ψ(−c)`. By
`traceOrZero_eq_of_conj_tensorUnit` the trace is that endomorphism, and the weil-conjectures
lemmas `adicSheafEquivCondensedModUnitIso_inv_comp_map_smul_comp_hom` and
`endTensorUnitRingEquiv_adicSheafEquivCondensedMod_map_smul` identify its image in `ℚ̄_ℓ` with
`ψ(−c)`.

## Instances

The imported weil-conjectures modules provide an essential-smallness instance for every category
under a universe hypothesis (`CategoryTheory.InternalAbelianSheafModule.comparison_essentiallySmall`),
a second tensor structure on abelian sheaves
(`CategoryTheory.sfbRegularAbMonoidal`, `CategoryTheory.sfbRegularAbSymmetric`) and a second
monoidal structure on the pullback functors
(`AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullMonoidal`). They are removed as
instances in this module, so that the ring object structure of `ℚ̲̄_ℓ` and the monoidal
structure `CondensedRing.monoidal_upperStar` used by
`endTensorUnitRingEquiv_traceOrZero_galoisUpperStarEnd` are the ones found.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
  de Weil*, Publ. Math. IHÉS 65 (1987), `laumon-1987-fourier-weil`, (1.1.3), pp. 138–139: the
  sheaf `L_ψ` and its rank-one Galois action.
- The categorical trace, the Galois action `galoisUpperStarEnd`, the ring isomorphism
  `End (𝟙_) ≅ ℚ̄_ℓ` and the scalar comparison are from the weil-conjectures library
  (`WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelGaloisTrace`,
  `WeilConjectures.SixFunctors.ProEtale.Adic.CondensedModelScalar`).
