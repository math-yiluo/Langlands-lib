# Transport of relative differential forms along commutative squares

The module `Langlands.AlgebraicGeometry.RelativeFormTransport` turns the canonical
sheaf-level comparison maps of relative differentials into a calculus on sections, and
uses it to carry global frames of relative differentials along commutative squares. All
declarations are in the namespace `Langlands.Scheme` and work for schemes in an arbitrary
universe `u`.

Throughout, a commutative square of schemes

```
X --g--> Y
|        |
fX       fY
v        v
T --b--> S
```

is given by morphisms `g`, `b`, `fX`, `fY` and a proof `w : g ≫ fY = fX ≫ b`. The sheaf
`relativeDifferentials fY` is `Ω_{Y/S}` and `relativeDifferentials fX` is `Ω_{X/T}`.

## Transport on sections

`formTransport g b w h`, for opens `W` of `Y` and `V` of `X` with `h : V ≤ g ⁻¹ᵁ W`, is a
map `Γ(Ω_{Y/S}, W) → Γ(Ω_{X/T}, V)` which is semilinear over the ring homomorphism
`g.appLE W V h : Γ(Y, W) → Γ(X, V)`. It is defined as the component on `W` of the
published comparison `relativeDifferentialsSquarePushforwardMap g b w : Ω_{Y/S} ⟶ g_* Ω_{X/T}`
followed by restriction from `g ⁻¹ᵁ W` to `V`; `formTransport_apply` records this
definition. Semilinearity follows from `Scheme.Modules.Hom.app_smul` and
`Scheme.Modules.map_smul`. Geometrically, `formTransport` is the pullback `g^*` of
relative one-forms along a morphism over `b`.

The module proves the following rules.

- `formTransport_D`: the transport of the differential `d a` of a function `a` on `W` is
  the differential of `g.appLE W V h a`. The proof combines
  `relativeDifferentialsSquarePushforwardMap_app_D` with the compatibility of the
  universal derivation with restriction (`RelativeDerivation.app_restrict`).
- `formTransport_restrict`: restricting a transported form to an open `V' ≤ V` is the
  transport to `V'`. It is functoriality of the restriction maps.
- `formTransport_of_restrict`: transporting the restriction of a form from `W` to
  `W' ≤ W` is transporting the form itself. It is naturality of the comparison map,
  followed by the auxiliary lemma `presheaf_map_homOfLE_map_homOfLE`, which states that
  two successive restrictions of a section are one restriction.
- `formTransport_comp`: for two squares `g ≫ fY = fX ≫ b` and `k ≫ fZ = fY ≫ c`, the
  transport along the composite square `(g ≫ k, b ≫ c)` is the composite of the two
  transports. The opens are arbitrary with `W' ≤ k ⁻¹ᵁ W`, `V ≤ g ⁻¹ᵁ W'` and
  `V ≤ (g ≫ k) ⁻¹ᵁ W`. The proof rewrites the inner transport with
  `formTransport_of_restrict` and applies the composition law
  `relativeDifferentialsSquarePushforwardMap_comp`.
- `formTransport_id`: transport along the identity square of `fX` is restriction. The
  proof identifies the comparison map of the identity square with the inverse of
  `Scheme.Modules.pushforwardId` by the universal property of relative differentials
  (`relativeDifferentials_hom_ext`), checked on differentials of functions.
- `formTransport_congr`: transport depends only on the morphisms `g` and `b`, not on the
  proofs of commutativity and of the inclusion of opens.
- `squareMap_app_sectionPullbackLE`: the canonical map
  `relativeDifferentialsSquareMap g b w : g^* Ω_{Y/S} ⟶ Ω_{X/T}` applied to the pulled-back
  section `sectionPullbackLE g _ h m` is `formTransport g b w h m`. The proof uses
  `app_sectionPullbackLE_eq_adjoint` and `relativeDifferentialsSquareMap_adjoint`.

## Frames

A global frame of an `O_X`-module `M` is an isomorphism
`SheafOfModules.free (R := X.ringCatSheaf) I ≅ M` for a finite type `I`; for each open `U`
it gives the basis `globalSectionBasis e U` of `Γ(M, U)` over `Γ(X, U)` (module
`Langlands.AlgebraicGeometry.FreeSectionPullback`).

- `globalSectionBasis_restrict`: the members of `globalSectionBasis e U` restrict to the
  members of `globalSectionBasis e V` for `V ≤ U`. The proof uses the compatibility of the
  free generators with restriction and the naturality of `e.hom`.
- `transportedFrame g b w E`: if the canonical map `relativeDifferentialsSquareMap g b w`
  is an isomorphism, a global frame `E` of `Ω_{Y/S}` gives the global frame
  `globalFreePullbackIso g E ≪≫ asIso (relativeDifferentialsSquareMap g b w)` of
  `Ω_{X/T}`. `globalSectionBasis_transportedFrame` proves that its members on `V` are the
  transports `formTransport g b w h` of the members of `E` on `U`, for any `h : V ≤ g ⁻¹ᵁ U`.
  The proof combines `squareMap_app_sectionPullbackLE`, `sectionPullback_globalSectionBasis`
  and `globalSectionBasis_restrict`.
- `baseChangeFrame f b E`: for `f : X ⟶ S` and `b : T ⟶ S`, the frame of the relative
  differentials of the second projection `X ×_S T ⟶ T` obtained from a frame `E` of
  `Ω_{X/S}`. It is `transportedFrame` along the cartesian square of the fibre product,
  whose comparison map is invertible by `relativeDifferentialsBaseChangeIsIso`.
  `globalSectionBasis_baseChangeFrame` proves that its members are the transports of the
  members of `E` along the first projection.
- `relativeDifferentialsSquareMap_isIso_of_isPullback`: for any square with
  `IsPullback g f' f b`, the canonical map `relativeDifferentialsSquareMap g b hP.w` is an
  isomorphism. The proof factors `g` as the comparison isomorphism `l` to the fibre product
  followed by the first projection. The comparison map of the square of `l` over the
  identity of `S'` is invertible by `relativeDifferentialsOpenImmersionIsIso` (an
  isomorphism is an open immersion), that of the fibre product square by
  `relativeDifferentialsBaseChangeIsIso`, and `relativeDifferentialsSquareMap_comp` and
  `relativeDifferentialsSquareMap_congr` identify their composite with the map of the given
  square up to the invertible comparison `Scheme.Modules.pullbackCongr`.
- `pullbackSquareFrame hP E` is `transportedFrame` along such a pullback square, and
  `globalSectionBasis_pullbackSquareFrame` identifies its members with transports. This
  covers base change along any morphism, including restriction over an open subscheme of
  the base, and transport along isomorphisms of schemes over a base. Restricting a frame to
  an arbitrary open subscheme of the total space over the same base is not of this form,
  since such a square is in general not cartesian. For it, use `transportedFrame` for the
  inclusion and the identity of the base, whose comparison map is invertible by
  `relativeDifferentialsOpenImmersionIsIso`.

## Provenance

The module is an internal derivation from the published sheaf-level comparison maps
(`relativeDifferentialsSquarePushforwardMap`, `relativeDifferentialsSquareMap` and their
composition laws in `Langlands.AlgebraicGeometry.RelativeDifferentialsBaseChangeTransport`),
the base-change and open-immersion isomorphisms (`relativeDifferentialsBaseChangeIsIso`,
`relativeDifferentialsOpenImmersionIsIso`), and the section bases of
`Langlands.AlgebraicGeometry.FreeSectionPullback`. It is the section-level form of the
functoriality of relative differentials along commutative squares and of their
compatibility with base change. It contains no assumption beyond the hypotheses stated
in each declaration.
