# Transport of completion data along the Galois group

Module `Langlands.Correspondence.Laumon.CompletionSwanTransport`, namespace
`Langlands.Henniart.Laumon`. Let `C` be an integral scheme with function field `K = K(C)` and
separable closure `K^sep`. A completion datum at a place `Q` (`PlaceCompletionDatum C W Q`, from
`Langlands.Correspondence.Laumon.EulerPoincare`) consists of a Laurent series field `κ((t))`, an
embedding `ι : K^sep → κ((t))^sep` and an isomorphism `φ` from the absolute Galois group of
`κ((t))` to the decomposition group `Gal(K^sep/K_Q)`. The Swan conductor `completionSwan` of a
lisse sheaf is Laumon's `ladicSwan` of the local monodromy along `φ⁻¹` (G. Laumon,
*Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de Weil*, Publ.
Math. IHÉS 65 (1987), (2.1.2.5) and (2.2.1)).

This module moves a datum from `Q` to a conjugate place `Q'`. Let `τ ∈ Gal(K^sep/K)` carry the
decomposition field of `Q` onto that of `Q'`. Then the transported datum consists of `ι ∘ τ⁻¹`
and `φ` followed by conjugation by `τ`. If the local monodromies at `Q` and `Q'` are both the
restriction of the generic monodromy, the Swan conductor does not change. The places above a
point are conjugate under the Galois group (at each finite Galois level, J.-P. Serre, *Local
Fields*, GTM 67, Springer, 1979, I §7, Proposition 19). The module shows that this conjugation
does not change the Swan conductor of the data of `EulerPoincare`.

## Representation-theoretic lemmas

- `invariants_comp_of_surjective`, `coinvariantsKer_comp_of_surjective`: restricting a
  representation along a surjective group homomorphism changes neither its invariants nor the
  kernel of the map to its coinvariants. Both are direct from the definitions: every element of
  the target group has a preimage.
- `fixedVectors_comp_comap`, `coinvariantsKer_comp_comap`: for a surjection `e : H → G` and a
  subgroup `S` of `G`, the vectors fixed by `e⁻¹(S)` acting through `e`, and the coinvariant
  kernel of `e⁻¹(S)`, are those of `S`. The representation of `e⁻¹(S)` is the representation of
  `S` restricted along the surjection `e⁻¹(S) → S` (`MonoidHom.subgroupComap_surjective`).
- `FiniteRepresentation.restrictConjEquiv` (a definition): if `f₂ ∘ f₁ = g f(·) g⁻¹`, the action
  of `g` is an equivalence from the restriction of `B` along `f` to its restriction along `f₁`
  and then `f₂`. The inverse is the action of `g⁻¹`, and the intertwining identity is
  `g f(x) = (g f(x) g⁻¹) g`.

## Slopes under a group isomorphism

- `slopeSummand_comp_mulEquiv`: for a group isomorphism `e : H' ≃ H`, the slope summands of
  `A` restricted along `e`, with groups acting through `f ∘ e`, are those of `A` acting through
  `f`. The preimage under `f ∘ e` of a subgroup is the preimage under `e` of its preimage under
  `f` (`Subgroup.comap_comap`). The previous lemmas then apply in each case of the definition of
  `slopeSummand`.
- `ladicSwan_comp_mulEquiv`: consequently `ladicSwan (f ∘ e) (A|_e) = ladicSwan f A`.
  `ladicSwan` is the real `finsum` over all `μ` of `μ · finrank V_μ`; by the previous lemma the
  terms agree for every `μ`, so the two `finsum` values are equal. No finiteness of the support
  is used; when the support is infinite both values are `0` by the `finsum` convention.

## Transport of a datum

- `decompositionConj` (a definition), with `decompositionConj_apply` and
  `decompositionConj_symm_apply`: for `τ` carrying the decomposition field of `Q` onto that of
  `Q'`, conjugation `σ ↦ τ σ τ⁻¹` is a topological group isomorphism
  `Gal(K^sep/K_Q) ≃ Gal(K^sep/K_{Q'})`. It is built from the Library's semilinear transport
  (`semilinearRestrict`, `semilinearAutCongr`, `semilinearGaloisHomeomorph` in
  `Langlands.LocalFactor.Ramification.Herbrand.SemilinearTransport`).
- `PlaceCompletionDatum.transport` (a definition): let `D` be a datum at `Q`, and suppose that
  `v ∘ D.ι ∘ τ⁻¹` is at most one on the integral closure at `Q'` and less than one exactly on
  `Q'`, where `v` is the valuation of `κ((t))^sep`. Then the following is a datum at `Q'`: the
  same field `κ`, the embedding `ι₀ ∘ τ⁻¹` of the decomposition field of `Q'`, the embedding
  `ι ∘ τ⁻¹`, and `φ` followed by `decompositionConj τ`. Density holds because `τ⁻¹` is
  surjective. Compatibility with `φ` holds because `ι (τ⁻¹ (τ φ(σ) τ⁻¹ a)) = ι (φ(σ) (τ⁻¹ a))`.
- `completionSwan_transport`: assume the local monodromies at `Q` and `Q'` are equivalent to
  the restrictions of the generic monodromy along `Gal(K^sep/K_Q) → Gal(K^sep/K)` and
  `Gal(K^sep/K_{Q'}) → Gal(K^sep/K)`. These are the hypotheses that the Library's
  `BoundaryStalkInertiaStatement` provides above a closed point. Then the transported datum
  has the same `completionSwan` as `D`.

  Proof. The Swan conductor of the transported datum is `ladicSwan` along
  `φ⁻¹ ∘ decompositionConj(τ)⁻¹` of the local monodromy at `Q'`. Replace that monodromy by the
  restricted generic monodromy (`ladicSwan_eq_of_equiv`). Use the action of `τ⁻¹`
  (`restrictConjEquiv`) to pass to the restriction of the generic monodromy along `Q` composed
  with the conjugation. Then remove the conjugation (`ladicSwan_comp_mulEquiv`), and return to
  the local monodromy at `Q` (`ladicSwan_eq_of_equiv`).
