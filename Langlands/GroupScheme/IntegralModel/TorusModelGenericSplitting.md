# The generic fibre of a split integral torus of a model

Module `Langlands.GroupScheme.IntegralModel.TorusModelGenericSplitting`, namespace
`Langlands.GroupScheme.IntegralModel`.

Let `R` be a domain with fraction field `K`, `M : IntegralModel R K G` a model, and `T₀` a
commutative group scheme over `R` that is affine, flat and of finite type, with a homomorphism
`iT₀ : T₀.toGrp ⟶ M.group`. Let `A` be a domain with fraction field `L` over `R`, with
compatible maps `R → A → L` and `R → K → L`, and let
`e : (T₀)_A ≅ splitTorus (Spec A) I` be a splitting of `T₀` over `A`.

## Declarations

- `torusSelfModel T₀`: `T₀` as an integral model of its own generic fibre, with the identity
  generic identification. `torusSelfModelHom M T₀ iT₀`: `iT₀` as a model homomorphism for the
  generic map `M.genericTorusMap T₀ iT₀`.
- `genericTorusIso T₀ A L e`: the isomorphism of commutative group schemes over `L` from the
  coordinate split torus to the base change to `L` of the generic fibre of `T₀`. It is composed of
  the inverse of `splitTorus.baseChangeIso`, the base change of `e⁻¹`, and the generic
  identification `baseChangeGenericIso` of `torusSelfModel T₀` extended to `A`.
- `genericSplitTorusHom_baseChange`: the generic fibre
  `(M.baseChange A L).genericSplitTorusHom (e.inv ≫ iT₀_A)` equals
  `groupHom (genericTorusIso T₀ A L e).hom` followed by the base change to `L` of
  `M.genericTorusMap T₀ iT₀`. The proof is `baseChangeGenericIso_naturality` for
  `torusSelfModelHom`.
- `genericRootDatum T₀ A L e P`: a coordinate root datum `P` on `I → ℤ` transported, through
  `CoordinateRootDatum.fieldRealization L P` and `torusTransportRootDatum`, to the character and
  cocharacter lattices of the base change to `L` of the generic fibre of `T₀`. The root indices
  are unchanged.
- `isRootDatumOf_genericRootDatum`: if `P` is a fibrewise root datum of `e.inv ≫ iT₀_A`
  (`IsFibrewiseRootDatumOf`), then `genericRootDatum T₀ A L e P` is the root datum
  (`IsRootDatumOf`) of the base change to `L` of `M.genericTorusMap T₀ iT₀`
  (`isRootDatumOf_genericSplitTorusHom` and `IsRootDatumOf.torusTransport`).
  `genericRootDatum_isReduced`: it is reduced (`fieldRealization_isReduced`,
  `torusTransportRootDatum_isReduced`).
- `lieMap_mem_weightSpace_genericSplitTorusHom`: for an integral model `N` over `A` with smooth
  group and a coordinate split torus `i` of `N.group`, the generic Lie map `N.lieMap` sends the
  integral exponent weight space of `i` for an exponent `m` into the weight space of
  `N.genericSplitTorusHom i` for `splitTorus.exponentCharacter _ I m`. The proof combines
  `splitTorus.exponentWeightSpace_baseChange_mem`, the identification
  `exponentWeightSpace_eq_weightSpace_exponentCharacter`, `Lie.smoothSchemeScalarExtension_tmul`
  and `lieKernelHomLinear_mem_weightSpace_of_transport` along the generic identification.
- `mem_range_of_smul_lieMap_mem_lieLattice`: let `X₀ : A ≃ₗ[A] W` trivialize an integral exponent
  weight space `W` of a smooth model. If `c • N.lieMap (X₀ 1)` lies in the Lie lattice
  `N.lieLattice` for some `c ∈ L`, then `c` is the image of an element of `A`. The proof extends
  the `A`-linear functional `X₀⁻¹ ∘ exponentProjection` to an `L`-linear functional on the generic
  Lie algebra through `LinearMap.liftBaseChange` and `lieBaseChangeEquiv`; it takes the value `c`
  on `c • N.lieMap (X₀ 1)` and integral values on the Lie lattice.

These are derived results from Library constructions; they add no axiom.
