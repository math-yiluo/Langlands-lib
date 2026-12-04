# Lisse lifts of the local Fourier transforms

The module `Langlands.Correspondence.Laumon.LocalFourierLisseLift` constructs functors to
arithmetic lisse sheaves on the punctured Fourier ends that lift the raw local Fourier stalks of a
compatible system, in the sense of `IsLocalFourierLisseLift` (module
`Langlands.Correspondence.Laumon.LocalFourierInverse`), and proves that two such lifts on the same
inputs are isomorphic functors.

Laumon defines the local Fourier transforms `F^(e,e')` as Galois representations on stalks of
vanishing cycles (1987, Définition (2.4.2.3), p. 163). He regards them as lisse sheaves on the
punctured traits through the equivalence between lisse `ℚ̄_ℓ`-sheaves on the generic point of a
henselian trait and continuous finite-dimensional ℓ-adic Galois representations defined over finite
extensions of `ℚ_ℓ` (1987, (2.1.2)–(2.1.2.1), p. 152). This module makes the passage from
representations to sheaves functorial. The only input is the theorem
`ladicFieldMonodromyStatement` (module `Langlands.Correspondence.Laumon.FieldMonodromyLadicProof`).
Its first clause gives, for a field `K` with separable closure `Ω`, that the monodromy functor
`fieldMonodromyFunctor ℓ K Ω` is full and faithful and that every finite-dimensional representation
of `Gal(Ω/K)` satisfying `IsLadicContinuous` and `IsLadicDefinedOverFiniteExtension` is equivalent
to the monodromy of a lisse sheaf. The hypothesis that a stalk is such a representation is
`IsContinuousFiniteModelStalk` (module `Langlands.Correspondence.Laumon.NearbyCycleContinuity`). The
module does not prove that hypothesis for any local Fourier stalk.

All declarations are in the namespace `Langlands.Henniart.Laumon`.

## General category lemmas

- `stalkAction_naturality_aux`: for an adjunction `F ⊣ G`, a functor `R`, a functor `LT` with an
  isomorphism `cT : F ≅ F ⋙ LT`, and maps `T : LT St ⟶ St`, `T' : LT St' ⟶ St'` and `h : St ⟶ St'`
  with `T ≫ h = LT(h) ≫ T'`, the endomorphisms
  `R(adj.homEquiv (cT_{G St} ≫ LT(ε_St) ≫ T))` and the corresponding one for `St'` are
  intertwined by `R(G h)`. This is the shape of `pointStalkAction`.
- `transport_naturality_aux`: for isomorphisms `cPx : LPx ≅ Lx ⋙ LP` and `cxs : Lxs ≅ Ls ⋙ Lx`, a
  map `g : K ⟶ K'`, maps `E₁, E₂` with `E₁ ≫ Lxs(g) = LPx(g) ≫ E₂` and maps `A₁ : Ls K ⟶ K`,
  `A₂ : Ls K' ⟶ K'` with `Ls(g) ≫ A₂ = A₁ ≫ g`, the composites
  `cPx⁻¹ ≫ E ≫ cxs ≫ Lx(A)` satisfy the corresponding naturality square with `Lx(g)` and
  `LP(Lx(g))`.
- `map_comp_map_eq_aux`: a functor carries an equation `a ≫ b = a' ≫ b'` to the equation of the
  images.
- `map_s_map_id_aux`, `map_s_map_comp_aux`: maps `Q(s(P g))` built from functors `P`, `Q` and a
  map `s` on morphisms preserve identities, respectively compositions, if `s` does.
- `nested_map_id_aux`, `nested_map_comp_aux`: the same for maps
  `Q₄(Q₃(Q₂(Q₁(s(P₂(P₁ g))))))` built from six functors and a map `s`.

The concrete lemmas below are obtained by instantiating these general lemmas, rather than by
rewriting directly in the derived categories involved.

## Naturality of the stalk action

- `eqToHom_comp_leftDerivedUpperStar_map`: transport along an equality of points `y₁ = y₂`
  commutes with the derived pullback of a map of complexes.
- `pointStalkAction_comp_pointComplexMap`: let `C`, `C'` be complexes on the special fibre of a
  strict chart with maps `act σ hσ : L(s_σ)^* C ⟶ C` and `act' σ hσ : L(s_σ)^* C' ⟶ C'`, and
  let `g : C ⟶ C'` satisfy `L(s_σ)^*(g) ≫ act' σ hσ = act σ hσ ≫ g`. Then, at a point `x` with
  `x ≫ s_σ = T_τ ≫ x`, the stalk actions `pointStalkAction` (module
  `Langlands.Correspondence.Laumon.NearbyCycleContinuity`) of `C` and `C'` are intertwined by
  the map `pointComplexMap Λ (Lx^*(g))` of stalk coefficient complexes. This is `pointStalkAction_naturality` with the intertwining hypothesis read in the reverse direction. [Stalks of vanishing cycles](VanishingStalkFromNearby.md)

## Lifts over a field

Let `K` be a field with separable closure `Ω` (`IsSepClosure K Ω`).

- `lisseStalkMap_eq_homEquiv`: the stalk map `lisseStalkMap ℓ K Ω g` of a morphism of lisse
  sheaves is the linear map underlying `(fieldMonodromyFunctor ℓ K Ω).map g`. This holds by
  definition.
- `lisseStalkMap_preimage`: if the monodromy functor is full, the stalk map of the preimage of a
  morphism `f` of monodromy representations is the linear map underlying `f`.
- `exists_fieldMonodromy_lift`: let `C` be a category, `M X` a `Γ ℚ̄_ℓ`-module for each object `X`
  (`Γ ℚ̄_ℓ` the ring of global sections of `Profinite.padicAlgClRingObj ℓ`), `act X σ` an
  endomorphism of `M X` for each `σ ∈ Gal(Ω/K)`, and `m g : M X ⟶ M Y` for each morphism
  `g : X ⟶ Y`. Assume `m` preserves identities and compositions, `act X σ ≫ m g = m g ≫ act Y σ`,
  and `IsContinuousFiniteModelStalk ℓ (M X) (act X)` for every `X`. Then there are a functor
  `F : C ⥤ LisseSheaf ℓ (Spec K)` and `ℚ̄_ℓ`-linear isomorphisms `θ X` from the monodromy
  representation of `F X` onto `M X`, with scalars restricted along
  `Profinite.PadicAlgCl.constRingHom` (`localFourierStalkScalars`), such that each `θ X`
  intertwines the Galois action with `act X` (`IsLocalFourierStalkIdentification`) and
  `θ Y ∘ lisseStalkMap (F.map g) = m g ∘ θ X` for every `g : X ⟶ Y`.

  Proof: `IsContinuousFiniteModelStalk` gives a finite-dimensional continuous ℓ-adic
  representation `V X` defined over a finite extension of `ℚ_ℓ` with an additive isomorphism onto
  `M X` that is semilinear for `constRingHom` and intertwines the actions. The essential
  surjectivity clause of `ladicFieldMonodromyStatement` gives a lisse sheaf `W X` whose monodromy is
  equivalent to `V X`; `θ X` is the composite. A morphism `g` gives the intertwining map
  `θ Y⁻¹ ∘ m g ∘ θ X` of monodromy representations, and `F.map g` is its preimage under the full
  and faithful monodromy functor. Faithfulness gives the functor laws from those of `m`.
- `nonempty_iso_of_monodromy_equiv`: let `F, F' : C ⥤ LisseSheaf ℓ (Spec K)` and let `e X` be
  `ℚ̄_ℓ`-linear isomorphisms from the monodromy representation of `F X` onto that of `F' X` that
  intertwine the actions of `Gal(Ω/K)` and satisfy
  `e Y ∘ lisseStalkMap (F.map g) = lisseStalkMap (F'.map g) ∘ e X` for every `g : X ⟶ Y`. Then
  `F` and `F'` are isomorphic functors. The components are the preimages, under the full and
  faithful monodromy functor, of the isomorphisms of representations given by `e X`; faithfulness
  gives their naturality.
- `nonempty_iso_of_fieldMonodromy_lift`: let `M`, `act` and `m` be as in
  `exists_fieldMonodromy_lift`, but without the hypotheses on them. If two functors `F`, `F'` to
  `LisseSheaf ℓ (Spec K)` come with isomorphisms `θ X`, `θ' X` of their monodromy representations
  onto `M X` (scalars restricted by `localFourierStalkScalars`), each intertwining the Galois
  action with `act X` and carrying the stalk maps to the maps `m g`, then `F` and `F'` are
  isomorphic. This is `nonempty_iso_of_monodromy_equiv` applied to the composites
  `θ' X⁻¹ ∘ θ X`.

## Functoriality of the local Fourier stalks

Let `k` be a finite field of characteristic different from `ℓ`, `ψ` an additive character of `k`
with values in `ℚ̄_ℓ`, `φ` a local Fourier phase and `S` a compatible system of maps on the
vanishing cycles of the local Fourier chart (`LocalFourierSystem`, module
`Langlands.Correspondence.Laumon.LocalFourier`).

- `localFourierLisseInputMap_id`, `localFourierLisseInputMap_comp`: the maps of degree-zero input
  complexes induced by morphisms of lisse sheaves at an end preserve identities and compositions.
  These two lemmas hold for every field `k` and need none of the other data.
- `localFourierStalkMap_id`, `localFourierStalkMap_comp`: the stalk maps `localFourierStalkMap`
  preserve identities and compositions. These follow from the unit and composition laws of the
  maps `Φ(g)` of `S` (`VanishingCyclesMaps.IsFunctorial`).
- `localFourierStalkAction_comp_stalkMap`: for every map `g : C ⟶ C'` of input complexes and every
  `σ ∈ Gal(endGenericClosure k/endField k)`,
  `localFourierStalkAction ℓ ψ φ S C σ ≫ localFourierStalkMap ℓ ψ φ S g =
  localFourierStalkMap ℓ ψ φ S g ≫ localFourierStalkAction ℓ ψ φ S C' σ`. It follows from
  `pointStalkAction_comp_pointComplexMap`, whose hypothesis on `g` is the naturality of the action
  maps of `S` in the second clause of `VanishingCyclesMaps.IsEquivariant`.

## Lisse lifts of local Fourier phases

- `exists_isLocalFourierLisseLift`: in the setting of the previous section, let `e₁` and `e₂` be
  Fourier ends, `C` a category and `I : C ⥤ LocalFourierEndLisse k ℓ e₁`. Assume that for every
  object `X` the raw Fourier stalk `localFourierStalk ℓ ψ φ (localFourierInput ℓ (I.obj X))`,
  with the action `localFourierStalkAction ℓ ψ φ S`, satisfies `IsContinuousFiniteModelStalk`.
  Then there is a functor `F : C ⥤ LocalFourierEndLisse k ℓ e₂` with
  `IsLocalFourierLisseLift ℓ ψ φ S I F`. The proof applies `exists_fieldMonodromy_lift` to
  `K = endField k` and `Ω = endGenericClosure k`, with `m g` the stalk map of the input map of
  `I.map g`. Every punctured end `puncturedEnd k e` is `Spec (endField k)`, so the functor it
  gives takes values in `LocalFourierEndLisse k ℓ e₂` for any `e₂`.
- `localFourierLisseLift ℓ ψ φ S e₂ I hI`: a functor `C ⥤ LocalFourierEndLisse k ℓ e₂` chosen,
  by the axiom of choice, among those given by `exists_isLocalFourierLisseLift` under the same
  hypothesis `hI`. The theorem `isLocalFourierLisseLift_localFourierLisseLift` states that it
  satisfies `IsLocalFourierLisseLift ℓ ψ φ S I`.
- `nonempty_iso_of_isLocalFourierLisseLift`: for Fourier ends `e₁`, `e₂`, a category `C` and
  `I : C ⥤ LocalFourierEndLisse k ℓ e₁`, any two functors `F, F' : C ⥤ LocalFourierEndLisse k ℓ e₂`
  with `IsLocalFourierLisseLift ℓ ψ φ S I F` and `IsLocalFourierLisseLift ℓ ψ φ S I F'` are
  isomorphic. This needs no hypothesis on the stalks; it is `nonempty_iso_of_fieldMonodromy_lift`
  for `K = endField k` and `Ω = endGenericClosure k`. In particular every lift satisfying
  `IsLocalFourierLisseLift ℓ ψ φ S I` is isomorphic to `localFourierLisseLift ℓ ψ φ S e₂ I hI`.

## References

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
  Weil*, Publ. Math. IHÉS 65 (1987), 131–210: (2.1.2)–(2.1.2.1), p. 152; Définition (2.4.2.3),
  p. 163.
