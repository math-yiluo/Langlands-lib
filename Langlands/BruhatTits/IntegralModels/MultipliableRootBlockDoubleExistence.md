# Closed embeddings of doubled root group models into block models

Module `Langlands.BruhatTits.IntegralModels.MultipliableRootBlockDoubleExistence`. All
declarations are at an arbitrary universe `u`.

## Statements

- `Langlands.GroupScheme.IntegralModel.eq_of_pullback_map_eq`: for a commutative ring `R` with
  fraction field `K` and morphisms `α β : Y ⟶ Z` over `Spec R` with `Y` flat and `Z` separated, if the
  base changes of `α` and `β` to `Spec K` are equal, then `α = β`.

In namespace `Langlands.Geometry.Building.ValuedUnitaryHeisenbergCoordinates`, for valued unitary
coordinates with a Heisenberg normal form `Q` of a relative root `a` over `K = inertiaFixedField F`
(module `MultipliableRootGroupHeisenbergCoordinates`), with `2a` a relative root:

- `map_ψ_comp_jU Q w`: for a rational point `w` of the Weil restriction `R_{E/K} U_{L/E}`
  (`Q.coords.weilGroup`), applying first `ψ : R_{E/K} U_{L/E} → Q.U` and then `j_U : Q.U → G` to
  `w` gives the image of `w` in `G(K)` under the coordinate inclusion `Q.coords.inclusion`.
- `isClosedImmersion_of_block Q hQc hQ h2 y r hq hq₂ hk M M₂ hM hMpts hM₂pts φ`: suppose
  `hQc : Q.coords.IsDoubleRootCentral` (the coordinate point of a parameter `(u, v)` lies in
  `U_{2a}(K)` exactly when `u = 0`) and `hQ : Q.IsChart` (`ψ` sends the Weil-restriction point
  of a parameter `(u, v)` to the chart point `incl(B v + H(u, u)) · sec(A u)` of the normal
  form). Let `q : U → G` and
  `q₂ : U₂ → G` represent `U_a` and `U_{2a}`, `k : U₂ → U` with `k ≫ q = q₂`, and `r ≥ 0`. Let `M`
  be a smooth model of `U` over `fixedFieldIntegers F` whose integral points map onto the block
  `U_{a,y,r} U_{2a,y,r}`, and `M₂` a model of `U₂` whose integral points map onto
  `U_{2a,y,r}`. Then the underlying morphism of every homomorphism `φ : M₂ → M` extending `k` is
  a closed immersion.

In namespace `Langlands.BruhatTits.IntegralModels`:

- `multipliableRootBlockDoubleExistence : MultipliableRootBlockDoubleExistenceStatement`. The
  models are the block model of `exists_blockModel` and the root-depth model of `U_{2a}` of
  `exists_unramifiedRootModel_congruence_of_noHigherRoots`. The homomorphism is given by the
  extension property of smooth models over the maximal unramified integers.

## Mathematical origin

Kaletha–Prasad, *Bruhat–Tits theory: a new approach* (2023), Proposition C.5.1 (printed
pp. 703–704), literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`, says that for a
multipliable root `a` the group `U_{a,x,r} · U_{2a,x,s}` has a smooth connected integral model;
its proof obtains the model by restriction of scalars from the models `X_{r,s}` of the unitary
group of §C.4 (printed pp. 699–701). In KP §C.4 the base field of the separable quadratic
extension is written `K` and the unitary group `U_{L/K}`; in the present module that base field
is `E = Q.coords.base`, a finite separable extension of the field `K = inertiaFixedField F` over
which `G` is defined, and the unitary group is `X = U_{L/E}`. In the proof of KP Corollary
C.4.3 (printed p. 701), for depths normalized as in KP Lemma C.4.1, the scheme underlying
`X_{r,s}` is the product `Y_r × Z_s` of a model of `Y = R_{L/E} G_a` and a model of the central
subgroup `Z = U⁰_{L/E}`, through the coordinate change KP (C.4.1) for a trace-one element `λ`
of maximal valuation (`λ ∈ L^{tr=1,max}`, KP (2.8.2)). KP does not state
separately that the model of the doubled root group is closed in the model of the block; that
statement, at the constant depth `r`, is the content of this module. The proof here does not
use the product decomposition of the model. It extends a retraction of `U_a` onto `U_{2a}` over
the integers and uses that a section of a separated morphism is a closed immersion.

## Proof

1. `eq_of_pullback_map_eq`: by the Library's `IntegralModel.hom_ext_of_genericPoints` it suffices
   to compare `α` and `β` on points over schemes over `K`. Such a point corresponds, through the
   adjunction `Over.mapPullbackAdj`, to a point of the base change, and
   `homEquiv_naturality_right_symm` moves `α` and `β` to their base changes.
2. `isClosedImmersion_of_block`:
   - The isomorphisms `U ≅ Q.U` and `U₂ ≅ Q.U₂` between representatives of the same root
     subgroups (`isoOfIsRepresentedBy`) intertwine `k` with the inclusion of the normal form,
     since `j_U` is a monomorphism.
   - The retraction of `MultipliableRootBlockDouble`, transported along these isomorphisms, is a
     morphism of schemes `ρ : U → U₂` with `k ≫ ρ = 𝟙` (`inclusion_comp_retraction`).
   - For an integral point `g` of `M`, its image `q(g)` in `G` lies in the block and in
     `U_a(K)`. The coordinate inclusion represents the root subgroup of `a`
     (`isRootSubgroup`), so `q(g)` is the coordinate point of a rational point `w` of
     `R_{E/K} U_{L/E}`, and the image of `g` in `Q.U` is `ψ(w)` because `j_U` is a monomorphism
     (`map_ψ_comp_jU`). By `retraction_mem_filtration`, which uses the hypotheses `hQc`, `hQ`
     and `r ≥ 0`, the image of `ρ(g)` under `q₂` lies in
     `U_{2a,y,r}`, the image of the integral points of `M₂`. Since `q₂` is a monomorphism,
     `ρ(g)` is an integral point of `M₂`.
   - By `exists_schemeHom_of_integralPoints` (module `SchemeMorphismExtension`; it needs `M`
     smooth and the base a Henselian discrete valuation ring with separably closed residue
     field, which holds for the maximal unramified integers, whose residue field is
     algebraically closed), `ρ` extends to a morphism `ρ_O : M → M₂` of the underlying schemes
     over the integers.
   - On generic fibres, identified with `U₂` and `U` by the generic isomorphisms of the models,
     `φ ≫ ρ_O` is `k ≫ ρ = 𝟙` (`Hom.genericIso_inv_comp`). Since `M₂` is flat and affine, hence
     separated, over the integers, `eq_of_pullback_map_eq` gives `φ ≫ ρ_O = 𝟙`.
   - The underlying morphism of `φ` is therefore a section of `ρ_O`, a morphism between affine
     schemes, hence separated. By Mathlib's `IsClosedImmersion.of_comp` it is a closed
     immersion.
3. `multipliableRootBlockDoubleExistence`:
   - Valued unitary coordinates `Q` with a Heisenberg normal form that satisfy
     `Q.coords.IsDoubleRootCentral` and `Q.IsChart` come from
     `exists_valuedUnitaryHeisenbergCoordinates`.
   - `M` is the block model and `M₂` the root-depth model of the root `2a`, which has no higher
     multiples (`hasNoHigherRoots_two_nsmul`).
   - The homomorphism `M₂ → M` exists by `IntegralModel.fixedField_hasSmoothHomExtension`.
     Indeed `k` maps `M₂(O)` into `M(O)`: the image of a point of `U_{2a,x,r}` lies in the block
     as `1 · v`, and `q` is a monomorphism.
   - The closed immersion is step 2.

Several equalities are proved as explicit chains (`calc`, `congrArg`, `Eq.mpr`) instead of
rewrites. Rewriting in goals that mix rational points with scheme morphisms makes Lean compare
unrelated morphisms by unfolding `Spec`, which does not finish in reasonable time.
