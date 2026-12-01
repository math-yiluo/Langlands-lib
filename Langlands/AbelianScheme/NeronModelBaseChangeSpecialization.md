# Specialization of Tate modules under base change of Néron models

The module compares the specialization isomorphisms of two Néron models related by a finite
separable extension of the fraction field. As an application it proves that the kernel form of
Grothendieck's orthogonality theorem, `NeronModel.OrthogonalityKernel` (module
`Langlands.AbelianScheme.StrictHenselianOrthogonalityKernelStatement`), descends from the
extension to the original field. This holds when the Néron model over the extension has
semiabelian geometric special identity component, and the module assumes the vanishing
statement `TateInjectiveSemiabelianKernelStatement` (module
`Langlands.AbelianScheme.TateInjectiveSemiabelianKernelStatement`) as a hypothesis.

## Setting

Throughout, the universe is `u` and:

- `W` and `W₁` are discrete valuation rings with fraction fields `L` and `L'`, with algebras
  `W → W₁`, `L → L'`, `W → L'` and scalar towers `W → W₁ → L'`, `W → L → L'`;
- `A` is an abelian scheme over `Spec L`, `N : NeronModel W L A` is a Néron model of `A`, and
  `N' : NeronModel W₁ L' A_{L'}` is a Néron model of the base change
  `A_{L'} = (AbelianScheme.baseChange (Spec.algebraMap L L')).obj A`;
- for the special-fibre results and the main theorem, `W` and `W₁` are strictly Henselian
  (`HenselianLocalRing`, `IsSepClosed` residue field); for the main theorem, also `L'/L` is
  finite (`Module.Finite L L'`) and separable (`Algebra.IsSeparable L L'`), `W → W₁` is local
  (`IsLocalHom (algebraMap W W₁)`) and the residue field extension is algebraic
  (`Algebra.IsAlgebraic (ResidueField W) (ResidueField W₁)`).

Write `k = AlgebraicClosure (ResidueField W)` and `k₁ = AlgebraicClosure (ResidueField W₁)`.
For a commutative group scheme `H`, `V_ℓ(H)` is the rational `ℓ`-adic Tate module
`GroupScheme.Tate.PrimeAdic.Rational`, and `V(f)` is the rational Tate map
`GroupScheme.Tate.PrimeAdic.rationalMap` of a homomorphism `f`; for a homomorphism `h` of
groups of points, `rationalPointMap ℓ h` is the induced map on rational Tate modules.

## Main results

- `Langlands.AbelianScheme.NeronModelBaseChangeOrthogonalityKernelStatement` (a `Prop`) and its
  proof `Langlands.AbelianScheme.neronModelBaseChangeOrthogonalityKernel`. Assume
  `TateInjectiveSemiabelianKernelStatement`. For `W`, `L`, `W₁`, `L'`, `A`, `N`, `N'` as in the
  setting above with all hypotheses of the main theorem, if
  `N'.HasGeometricSemiabelianReduction` (a relative identity component of the geometric
  special fibre of `N'` has a split semiabelian presentation) and `N'.OrthogonalityKernel`,
  then `N.OrthogonalityKernel`.
- `NeronBaseChange.orthogonalityKernel_of_baseChange`: the same statement with the data as
  implicit and instance arguments; the packaged statement is proved by applying it.
- `NeronBaseChange.inertiaInvariantTateEquiv_baseChange`: the compatibility of the
  specialization isomorphisms `NeronModel.inertiaInvariantTateEquiv` of `N` and `N'` (stated
  below, in the section on the special fibre comparison).

All declarations other than the packaged statement and its proof are in the namespace
`Langlands.AbelianScheme.NeronBaseChange`.

## Contents

### Restriction of points along a base morphism

- `restrictPoints b G`: for `b : S' ⟶ S` and a group object `G` over `S`, the group
  homomorphism from sections of `G` over `S` to sections over `S'` of the pullback of `G`
  along `b`, defined from `GroupScheme.baseChangePointsEquiv`. The lemmas
  `restrictPoints_left_fst`, `restrictPoints_left_snd` give its two pullback components,
  `restrictPoints_comp` its compatibility with homomorphisms, and `restrictPoints_bijective`
  its bijectivity when `b` is an isomorphism.
- `pointsMap β F`: for `F` from the pullback of `G` along `β : S' ⟶ S` to `H` over `S'`, the
  map of sections `x ↦ restrictPoints β G x ≫ F`.
- `commRestrictPoints b G`: `restrictPoints` for a commutative group scheme `G`, with values
  in the base change `(CommGroupScheme.baseChange b).obj G`.
- Lemmas on the canonical isomorphisms `GeometricSemiabelianDescent.commBaseChangeCompIso` and
  `GeometricSemiabelianDescent.commBaseChangeEqIso` of the Library, giving their pullback
  components (for example `commBaseChangeCompIso_hom_fst_fst`, `commBaseChangeEqIso_hom_fst`,
  `commBaseChange_map_fst`).

### The comparison of special fibres

`specialComparison β F φ hg`: given `F` from the pullback of `G` along `β : S' ⟶ S` to `H`,
morphisms `g : T ⟶ S`, `g₁ : T' ⟶ S'`, `φ : T ⟶ T'` and `hg : g = (φ ≫ g₁) ≫ β`, the
homomorphism from the pullback of `G` along `g` to the pullback along `φ` of the pullback of
`H` along `g₁`, composed of `commBaseChangeEqIso hg`, `commBaseChangeCompIso`, the base change
of `F` along `φ ≫ g₁`, and `commBaseChangeCompIso`. Applied below with `β = Spec W₁ ⟶ Spec W`,
`g` and `g₁` the geometric special points and `φ : Spec k ⟶ Spec k₁`, it is the geometric
special fibre of the morphism `u : A ×_S S' → A'` of SGA 7 I, Exposé IX, 3.3, transported to
`Spec k`.

`commRestrictPoints_specialComparison` proves, by comparing pullback components, that
restricting a section `x` of `G` along `g` and applying `specialComparison` gives the
restriction along `φ` of the restriction along `g₁` of `pointsMap β F x`.

### Point maps

`commRestrictPoints_bijective`; `postcompPoints_baseChange_comp_commRestrictPoints`
(postcomposition with the base change of `f` commutes with restriction of points);
`postcompPoints_comp_comp`; `postcompPoints_baseChange_injective` (over an isomorphism of
bases, postcomposition with the base change of `f` is injective on points if postcomposition
with `f` is); `rationalPointMap_postcompPoints_baseChange` (the rational Tate form of the
commutation).

### The generic fibre

- `genericSquare`: the square formed by the generic points `Spec L' ⟶ Spec W₁`,
  `Spec L ⟶ Spec W` and the maps `Spec W₁ ⟶ Spec W`, `Spec L' ⟶ Spec L` commutes.
- `genericBaseChangeIso N N'`: the isomorphism between the generic fibre of the base change of
  `N` to `W₁` and the generic fibre of `N'`; both are identified with `A_{L'}` through
  `N.genericIso` and `N'.genericIso`.
- `exists_baseChangeHom`: there is a homomorphism `F` from the base change of `N.group` to
  `W₁` to `N'.group` whose generic fibre is `genericBaseChangeIso N N'`. The base change of
  `N.group` is smooth, so the Néron mapping property of `N'`
  (`baseChange_map_surjective_of_neronModelPropertyBundle`, module
  `Langlands.AbelianScheme.NeronModelHomExtension`) extends the generic isomorphism.
- `genericComparison`, `hom_map_genericIso_inv_fst`, `restrictPoints_genericComparison`:
  morphism-level identities expressing that `F` induces the identity of `A_{L'}` on generic
  fibres.
- `geometricPointsHom_pointsMap`: for a point `t : Spec Ω ⟶ Spec L'` and an integral point
  `x` of `N`, the point `N'.geometricPointsHom t (pointsMap F x)` of `A_{L'}`, read as a point
  of `A` through `baseChangePointsEquiv`, is `N.geometricPointsHom (t ≫ Spec L' ⟶ Spec L) x`.
- `rationalBaseChange_eq_rationalPointMap`: the Library's rational Tate base change map
  `GroupScheme.Tate.PrimeAdic.rationalBaseChange` is the rational Tate map of
  `baseChangePointsEquiv`.
- `rationalBaseChange_geometricPointsHom_pointsMap`: the rational Tate form of
  `geometricPointsHom_pointsMap`, with the comparison
  `Tate.PrimeAdic.rationalBaseChange (Spec.algebraMap L L') A (Over.mk t) ℓ` from
  `V_ℓ(A_{L'})` at `t` to `V_ℓ(A)` at `t ≫ (Spec L' ⟶ Spec L)`.
- `rationalPointMap_geometricPointsHom_mem_rationalFixed`: the image of the rational Tate map of
  `geometricPointsHom` is contained in the fixed subspace of the fundamental group, by the
  Library lemma `Tate.PrimeAdic.range_rationalPointMap_eq_rationalFixed`.

### Augmentation vectors under a finite separable extension

`mem_augmentation_of_rationalBaseChange`. Let `t : Spec Ω ⟶ Spec L'` with `Ω` algebraically
closed, write `s = t ≫ (Spec L' ⟶ Spec L)`, and let `e` be the base change comparison from
`V_ℓ(A_{L'})` at `t` to `V_ℓ(A)` at `s`. If `e y` is fixed by the fundamental group
`π₁(L, s)` and lies in its augmentation submodule `⨆ g, range (ρ g - 1)`, then `y` lies in the
augmentation submodule for `π₁(L', t)`.

Proof. Let `Z = fieldExtensionCover L L'`, a finite étale cover of `Spec L`, and `x` the point
of its fibre at `s` given by `t`. The stabilizer `H` of `x` in `π₁(L, s)` has finite index
(orbit–stabilizer), so its normal core `H₀` is a normal subgroup of finite index, and the index
is nonzero in `ℚ_ℓ`. The averaging lemma
`Langlands.LinearAlgebra.fixed_inf_augmentation_le_augmentation_of_normal` puts `e y` in the
augmentation submodule of `H₀`. Each `h ∈ H₀` fixes `x`, so by
`exists_fundamentalGroupMap_eq_iff` it is the image of some `σ ∈ π₁(L', t)`; the equivariance
`Tate.PrimeAdic.rationalBaseChange_monodromy` gives `e (ρ' σ z - z) = ρ h (e z) - e z`, so
`range (ρ h - 1)` lies in the image under `e` of the augmentation submodule of `π₁(L', t)`.
Since `e` is bijective, `y` lies in that submodule.

### Geometric special fibres

- `identityComponent_geometricallyConnected`,
  `identityComponent_smooth_quasiCompact_connected`: a relative identity component `J` of the
  geometric special fibre of a Néron model is geometrically connected, smooth, quasi-compact
  and connected. The geometric special fibre is smooth as a base change of the smooth Néron
  model; `GroupScheme.RelativeIdentityComponent.smoothExistence` gives a geometrically
  connected relative identity component, and `J` inherits the properties through the open
  immersion `i`.
- `natCast_ne_zero_algebraicClosure`: a prime invertible in `W` is nonzero in `k`.
- `specialPointsHom_eq_commRestrictPoints`: the Library's reduction map of integral points
  `NeronModel.specialPointsHom` is `commRestrictPoints` along the geometric special point.
- `presentation_baseChange_quotientMap`: the quotient map of the base change of a split
  semiabelian presentation is the base change of its quotient map.
- `exists_isIso_geometricSpecialPoint_eq`: for a local homomorphism `W → W₁` of local rings
  with algebraic residue field extension, there is an isomorphism `φ : Spec k ⟶ Spec k₁` with
  `geometricSpecialPoint W = (φ ≫ geometricSpecialPoint W₁) ≫ (Spec W₁ ⟶ Spec W)`; it is
  `Spec` of an isomorphism `k₁ ≃ k` over the residue field of `W`
  (`IsAlgClosure.equivOfAlgebraic`).

### The special fibre comparison

Fix `F` with generic fibre `genericBaseChangeIso N N'` and `φ`, `hg` as in
`exists_isIso_geometricSpecialPoint_eq`.

- `postcompPoints_specialComparison_comp_specialPointsHom`, `rationalPointMap_specialComparison`:
  reduction of integral points of `N`, followed by `specialComparison`, equals `pointsMap F`,
  followed by reduction for `N'` and restriction along `φ`; first on points (from
  `commRestrictPoints_specialComparison`), then on rational Tate modules.
- `pointsMap_injective`: `pointsMap F` is injective, since after restriction to a geometric
  point of `Spec L'` it is the injective map `N.geometricPointsHom`.
- `fixedTateEquiv_baseChange`: if `e v' = v` for fixed vectors `v'` over `L'` and `v` over `L`,
  then `N'.fixedTateEquiv t ℓ hu' v'` is the image of `N.fixedTateEquiv s ℓ hu v` under the
  rational Tate map of `pointsMap F`.
- `exists_rationalFixed_rationalBaseChange`: every fixed vector `v` over `L` at `s` is `e y`
  for a vector `y` fixed by `π₁(L', t)`, namely the image of the integral-point vector of `v`
  under `pointsMap F` and `N'.geometricPointsHom t`.
- `exists_identityComponent_comparison`: for relative identity components `i : J ⟶` the
  geometric special fibre of `N` and `i' : J' ⟶` that of `N'`, there is `ψ` from `J` to the
  base change `J'_φ` of `J'` along `φ` with `ψ ≫ (i')_φ = i ≫ specialComparison`
  (`IsRelativeIdentityComponent.exists_comp_eq`, module
  `Langlands.GroupScheme.RelativeIdentityComponentMap`, with the base change of `i'` along `φ`
  a relative identity component of the base change).

From here on `W` and `W₁` are strictly Henselian and `φ` is an isomorphism.

- `rationalPointMap_specialComparison_injective`: `specialComparison` is injective on rational
  Tate modules of points. Reduction for `N` is bijective on rational Tate modules
  (`NeronModel.specialTateEquiv`), and the other side of
  `rationalPointMap_specialComparison` is a composite of injective maps (`pointsMap F`,
  `N'.specialTateEquiv` and restriction along the isomorphism `φ`).
- `rationalMap_injective_of_comp_eq`: `V(ψ)` is injective, because `V(i)` is injective
  (`i` is an open immersion) and `ψ ≫ (i')_φ = i ≫ specialComparison`.
- `inertiaInvariantTateEquiv_baseChange`: with `ψ` as above and fixed vectors `v'` over `L'`
  at `t`, `v` over `L` at `s` with `e v' = v`,
  `V(ψ) (N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi v)` equals the restriction along `φ` of
  `N'.inertiaInvariantTateEquiv t ℓ hℓ' hu' i' hi' v'`. The specialization isomorphism is
  `fixedTateEquiv`, then `specialTateEquiv`, then the inverse of `identityComponentTateEquiv`;
  the proof composes with the injective `V((i')_φ)` and chains
  `rationalPointMap_specialComparison`, `fixedTateEquiv_baseChange` and
  `rationalPointMap_postcompPoints_baseChange`.
- `rationalMap_comp_baseChange_eq_zero`: in the same situation, if `V(q')` kills the
  specialization of `v'` for a homomorphism `q'` out of `J'`, then `V(ψ ≫ (q')_φ)` kills the
  specialization of `v`.
- `rationalMap_eq_zero_of_baseChange`: let moreover `P'` be a split semiabelian presentation of
  `J'` whose quotient map kills the specialization of `v'`, and assume
  `TateInjectiveSemiabelianKernelStatement`. Then for every homomorphism `q : J ⟶ B` to an
  abelian scheme over `k`, `V(q)` kills the specialization of `v`. The previous lemma, with
  `q'` the quotient map of `P'` and `presentation_baseChange_quotientMap`, shows that
  `V(ψ ≫ quotient map of P'_φ)` kills it; `J` is smooth, quasi-compact and connected, `V(ψ)`
  is injective and `P'_φ` is a split semiabelian presentation of `J'_φ`, so the assumed
  statement applies over `k`.

### The main theorem

`orthogonalityKernel_of_baseChange`. Fix the data of `N.OrthogonalityKernel`: a prime `ℓ`
invertible in `W`, a relative identity component `i : J ⟶` the geometric special fibre of `N`,
`q : J ⟶ B`, an algebraically closed field `Ω`, `s : Spec Ω ⟶ Spec L` and a vector `v` fixed by
`π₁(L, s)` in its augmentation submodule.

1. `N'.HasGeometricSemiabelianReduction` gives a relative identity component `i' : J' ⟶` the
   geometric special fibre of `N'` and a split semiabelian presentation `P'` of `J'`;
   `exists_baseChangeHom` gives `F`.
2. `fieldExtensionCoverPoint` lifts `s` to `t : Spec Ω ⟶ Spec L'` with
   `t ≫ (Spec L' ⟶ Spec L) = s`. The prime `ℓ` is invertible in `W₁` and its powers in `L'`.
3. `exists_rationalFixed_rationalBaseChange` gives `y` fixed by `π₁(L', t)` with `e y = v`, and
   `mem_augmentation_of_rationalBaseChange` puts `y` in the augmentation submodule for
   `π₁(L', t)`.
4. `exists_isIso_geometricSpecialPoint_eq` gives `φ`, and
   `exists_identityComponent_comparison` gives `ψ`.
5. `N'.OrthogonalityKernel`, applied to `i'`, the quotient map of `P'` and `y`, shows that the
   quotient map kills the specialization of `y`; `rationalMap_eq_zero_of_baseChange` concludes
   that `V(q)` kills the specialization of `v`.

## Mathematical origin

Théorème 2.4 of SGA 7 I, Exposé IX (Grothendieck, *Modèles de Néron et monodromie*; registered
transcription `grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, file
`SGA7-I-Expose-IX-section-2.html`) states the orthogonality theorem over a Henselian trait, and
Grothendieck proves it with the canonical biextension of the identity components of the Néron
models of `A` and of its dual. The module does not follow that proof. It proves that the kernel
form of part b) passes from `L'` to `L`. Combined with the semiabelian case over `L'`, this
reduces the kernel form for `A` to the existence of a finite separable extension `L'` and a
strictly Henselian `W₁` over which `A_{L'}` has semiabelian reduction (Grothendieck's
potential semistable reduction theorem, SGA 7 I, Exposé IX, 3.6).

The ingredients are the canonical morphism `u : A ×_S S' → A'` of Corollaire 3.3 of the same
exposé (file `SGA7-I-Expose-IX-section-3.html`), the unique morphism from the base change of
the Néron model to the Néron model over `S'` inducing the identity on generic fibres; the
module uses only its existence by the Néron mapping property, not the conclusion of 3.3 that
`u` is an open immersion. Its compatibility with the specialization isomorphism of
Proposition 2.2.5 (the Library's `NeronModel.inertiaInvariantTateEquiv`) is checked map by map
on points. The comparison of the augmentation submodules of `π₁(L, s)` and `π₁(L', t)` by
averaging over a normal subgroup of finite index, and the transfer of the vanishing through a
homomorphism to a semiabelian group that is injective on Tate modules (the assumed
`TateInjectiveSemiabelianKernelStatement`), are not taken from that source.
