# Presheaves of smooth cohomology with constant coefficients

All declarations are in the namespace
`Langlands.Cohomology.SemilinearQuasiEtaleConstantPullback`.

Let `E` be a diagram of continuous semilinear `G`-spaces whose underlying
arrows satisfy `QuasiEtaleTransfer`. This module assembles the model's smooth
cohomology with constant coefficients of the objects of `E` into a presheaf on
the index category. Its maps are the pullback maps
`constantSmoothCohomologyPullback` of `SemilinearQuasiEtaleConstantPullback`
along the underlying arrows of `E`. The presheaf takes values in functors from
modules to smooth representations of `G`. Functoriality comes from
`constantSmoothCohomologyPullback_id` and `constantSmoothCohomologyPullback_comp`
of `SemilinearQuasiEtaleConstantPullbackComp`. The main instance is a diagram of
Hausdorff analytic spaces over a complete ultrametric field with étale arrows,
followed by coefficient-equivariant scalar extension.

## Setting

- `R : Type (max (u + 1) (v + 1) z w)` is a commutative ring, `M` is
  `ModuleCat R`, and `SR G` is the category `SmoothRep R G` of smooth
  representations of `G`, at the universes fixed in the Lean notation.
- The constant smooth sheaf functor of an action `ρ` of `G` on a space `Z` is
  `discreteConstantSheaf (semilinearCompactLiftSystem ρ)
  (twistedTopology ρ (varyingFieldQuasiEtaleTopology Z)) R`, as in
  `SemilinearQuasiEtaleConstantPullback`.
- `G` is a topological group. For a continuous semilinear `G`-space `P`,
  `ρS P` is its action `P.obj.ρAut` of `G` on the underlying space.

## Identity and composition along equal arrows

`constantSmoothCohomologyPullback_eq_id_of_eq R ρX h hf hρ q`: for an
endomorphism `f` of `X` with `h : f = 𝟙 X`, any proof `hf` of
`QuasiEtaleTransfer f` and any proof `hρ` of equivariance, the map
`constantSmoothCohomologyPullback` along `f` in degree `q` is the identity. After
substituting `f = 𝟙 X`, this is `constantSmoothCohomologyPullback_id`.

`constantSmoothCohomologyPullback_comp_of_eq R ρX ρY ρZ h hf hg hk hρf hρg hρk q`:
for arrows `f : X ⟶ Y`, `g : Y ⟶ Z` and `k : X ⟶ Z` with `h : k = f ≫ g`, and
any proofs of the transfer and equivariance hypotheses, the map along `k` equals
the map along `g` followed by the map along `f`. After substituting `k = f ≫ g`,
this is `constantSmoothCohomologyPullback_comp`.

The arrows are stated separately with an equation, so that these lemmas apply
to arrows of the form `SemilinearGSpace.forget.map (E.map a)` without rewriting
inside the dependent hypotheses.

## The presheaf of a diagram of semilinear spaces

Let `C` be a category, `E : C ⥤ SemilinearGSpace G`, `hE` a proof that
`SemilinearGSpace.forget.map (E.map a)` satisfies `QuasiEtaleTransfer` for every
arrow `a` of `C`, and `ref` a family of `HasFiniteEquivariantRefinements`
instances for the lift system of `ρS (E.obj c)` and its twisted topology, one
for every object `c`.

`semilinearConstantSmoothCohomologyPresheaf R E hE ref q : Cᵒᵖ ⥤ (M ⥤ SR G)`:

- at `c` it is the constant smooth sheaf functor of `ρS (E.obj c)` followed by
  `smoothCohomology (ρS (E.obj c)) R q`, so a module `N` goes to the model's
  smooth cohomology \(H^q(E(c)\{G\}, N)\) in degree `q`;
- at an arrow `a : c ⟶ d` of `C` it is `constantSmoothCohomologyPullback`
  along `SemilinearGSpace.forget.map (E.map a)`, with transfer hypothesis
  `hE a` and equivariance `SemilinearGSpace.forget_map_comm`;
- the identity law is `constantSmoothCohomologyPullback_eq_id_of_eq` with
  `E.map_id` and `SemilinearGSpace.forget.map_id`, and the composition law is
  `constantSmoothCohomologyPullback_comp_of_eq` with `E.map_comp` and
  `SemilinearGSpace.forget.map_comp`.

`semilinearConstantSmoothCohomologyPresheaf_obj` records the value on objects
by `rfl`. The value on an arrow is the pullback map by definition.

`semilinearConstantSmoothCohomologyPresheaf_map_eq_id`: if an endomorphism `a`
of `c` satisfies `SemilinearGSpace.forget.map (E.map a) = 𝟙 _`, then the
presheaf sends `a.op` to the identity. This applies to level towers in which
some group elements act trivially on a level.

## Étaleness through the saturation equivalence

`localizedSaturationEquivalence` is the equivalence between the localized
category of compatible presentations and the localized category of saturated
presentations, with forward functor `localizedSaturationFunctor`.

`etale_saturationInverse_map b hb`: if an arrow `b` of saturated presentations
is étale, then so is the image under `localizedSaturationFunctor` of the image
of `b` under the inverse of the equivalence. By `fun_inv_map`, this image is `b`
conjugated by the counit isomorphisms. Isomorphisms are étale and étale arrows
compose.

`etale_lift_saturationInverse_map B hB hT2 f`: for a diagram `B` of saturated
presentations with étale arrows whose images under the inverse of the
equivalence are Hausdorff (`hT2`), the lift of `B` followed by the inverse to
`(fixedFieldHausdorffProperty K).FullSubcategory` has arrows whose saturations
are étale. This is the hypothesis `hT` below for such diagrams.

## The coefficient presheaf

- `e : K ⟶ L` is an arrow of complete ultrametric fields, `hc` is
  `CoefficientActionContinuityStatement`, `G` acts on `L` over `K` through
  `φ : G →* CoefficientAutomorphisms e` with continuous orbit maps `hφ`, and
  `hE` is `GroundFieldExtensionEtaleStatement`. `EF` is
  `coefficientSemilinearExtension e hc G φ hφ`, and `ρE Z` is the action of `G`
  on `EF.obj Z`.
- `T : C ⥤ (fixedFieldHausdorffProperty K).FullSubcategory`, and `hT` states
  that the saturation of `(T.map a).hom` is étale for every arrow `a` of `C`.
  The hypothesis `ref` supplies `HasFiniteEquivariantRefinements` for the lift
  system of `ρE (T.obj c)` and its twisted topology, for every object `c`.

`coefficientConstantSmoothCohomologyPresheaf R e hc G φ hφ hE T hT ref q` is
`semilinearConstantSmoothCohomologyPresheaf` of `T ⋙ EF`. The transfer
hypothesis at an arrow `a` is
`quasiEtaleTransfer_coefficientSemilinearExtension_map` applied to `T.map a`
and `hT a`. At an arrow it is therefore the map
`coefficientConstantSmoothCohomologyPullback` along `T.map a`.

`coefficientConstantSmoothCohomologyPresheaf_obj` records the value on objects
by `rfl`. `coefficientConstantSmoothCohomologyPresheaf_map_eq_id`: if an
endomorphism `a` of `c` satisfies `T.map a = 𝟙 (T.obj c)`, then the presheaf
sends `a.op` to the identity. The underlying arrow of `EF.map (𝟙 _)` is the
identity by functoriality of `EF` and of the forgetful functor.

## Scope

The groups are the model's smooth cohomology on the Library's twisted
compact-probe site, for an arbitrary commutative ring and module, and the maps
are the model's pullback maps. The module does not compare them with étale
cohomology of algebraic varieties or with Berkovich's groups
\(H^q(X\{G\}, F)\). The section "The model and the groups of the source" of
`SemilinearQuasiEtaleGlobalComparison.Statement` describes the comparison such
an identification would require. The module also forms no colimit over `C`.

## Sources

M. Harris, *Galois properties of cohomological automorphic forms on GL(n)*,
J. Math. Kyoto Univ. 39-2 (1999), 299–318, printed p. 309 from (4.3) to
Proposition 4.4, and p. 310. Literature ID
`harris-1999-cohomological-automorphic-forms-525a222c4489ee9d`. Here \(\ell\)
is a rational prime and \(\mathcal{O}\) is the ring of integers of
\(L_\ell = L \otimes_{\mathbf{Q}} \mathbf{Q}_\ell\), where \(L\) is the
number field of definition of the coefficient representation (§3, printed
pp. 306–307), and \(\mathcal{O}_m = \mathcal{O}/\ell^m\mathcal{O}\). Harris
takes the constant étale sheaf of a free \(\mathcal{O}_m\)-module on the
Shimura variety \(S(GG, X_{n-1})_{K(N,m)}\) of level \(K(N,m)\), and states
that the spectral sequences are \(GG(\mathbf{A}_f^p)\)-equivariant as
\(K(N,m)^p\) varies. This motivates a presheaf of cohomology groups over the
levels. The present module builds such a presheaf on the model, for an
arbitrary diagram of semilinear spaces whose arrows satisfy
`QuasiEtaleTransfer`. Identifying it with Harris's groups and level maps
requires a comparison between his étale cohomology and the model's smooth
cohomology that is compatible with pullback.

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*
(unfinished manuscript, 1996), §1.2, pp. 3–5, for inverse images along
morphisms of spaces with operators and \(H^q(X\{G\}, F)\). Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`.
