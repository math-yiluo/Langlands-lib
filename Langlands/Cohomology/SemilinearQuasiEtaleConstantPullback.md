# Constant coefficients and pullback on smooth semilinear quasi-étale cohomology

All declarations are in the namespace
`Langlands.Cohomology.SemilinearQuasiEtaleConstantPullback`.

Let `f : X ⟶ Y` be an equivariant arrow of `SpaceOverField` satisfying
`QuasiEtaleTransfer f`. This module shows that the pullback of smooth
semilinear quasi-étale `G`-sheaves along `f` sends the constant smooth sheaf of
a module \(N\) on \(Y\) to the constant smooth sheaf of \(N\) on \(X\),
naturally in \(N\). Combined with `smoothCohomologyPullback` of
`SemilinearQuasiEtaleSmoothPullback`, this gives maps
\(H^q(Y\{G\}, N)\to H^q(X\{G\}, N)\) on the model's smooth cohomology with
constant coefficients, natural in \(N\). Here \(H^q(Y\{G\}, N)\) denotes
`smoothCohomology` of the constant smooth sheaf on the Library's twisted
compact-probe model. The last section applies the maps to étale maps of
Hausdorff spaces over a fixed field after coefficient-equivariant scalar
extension, the form in which level maps of the Library's analytic towers
arise.

## Setting

- `f : X ⟶ Y` is an arrow of `SpaceOverField.{u, v}` and
  `hf : QuasiEtaleTransfer f` is the hypothesis of
  `VaryingFieldQuasiEtalePostcompose`: postcomposition with `f` preserves and
  reflects `varyingFieldQuasiEtale` test arrows.
- `G : Type z` is a group, `ρX : G →* Aut X` and `ρY : G →* Aut Y`, and
  `hρ : ∀ g, (ρX g).asIso.hom ≫ f = f ≫ (ρY g).asIso.hom`.
- `R : Type (max (u + 1) (v + 1) z w)` is a commutative ring and `M` is
  `ModuleCat R`, as in `SemilinearQuasiEtaleGlobalComparison`.
- `JX` and `JY` are the twisted compact-probe topologies
  `twistedTopology ρX (varyingFieldQuasiEtaleTopology X)` and
  `twistedTopology ρY (varyingFieldQuasiEtaleTopology Y)`, and `Φ` is
  `twistedQuasiEtalePostcompose hf ρX ρY hρ`, the twisted postcomposition with
  `f` from `VaryingFieldQuasiEtalePostcompose`.
- From `discreteConstantSheafPullbackIso` on, `G` is a topological group and
  both lift systems `semilinearCompactLiftSystem ρX` and
  `semilinearCompactLiftSystem ρY` have `HasFiniteEquivariantRefinements` for
  `JX` and `JY`, the instance hypothesis under which `smoothCohomology` is
  defined.

Both twisted sites are essentially small, so sheafification of `ModuleCat R`
valued presheaves exists on them (Mathlib's `hasSheafifyEssentiallySmallSite`).
The constant smooth sheaf functor of an action `ρ` of `G` on a space `Z` is
`discreteConstantSheaf (semilinearCompactLiftSystem ρ)
(twistedTopology ρ (varyingFieldQuasiEtaleTopology Z)) R` of the module
`LocalActionConstant`: the constant sheaf of a module, which is discrete for the
lift system, as a smooth sheaf. For `ρX` and `ρY` the topology is `JX` and `JY`.

## Continuity of twisted postcomposition

`twistedQuasiEtalePostcompose_isCocontinuous`: `Φ` is cocontinuous for `JX` and
`JY`. A sieve on a twisted test object covers when the sieve of its ordinary
arrows covers. The proof applies the cocontinuity of the ordinary
postcomposition `quasiEtalePostcompose hf` to the pullback of the sieve along
the inclusion `ι` of ordinary test arrows.

`twistedQuasiEtalePostcompose_isContinuous`: `Φ` is continuous for `JX` and
`JY`. By `TwistedOver.isSheaf_iff_isSheaf_comp`, a presheaf on a twisted site is
a sheaf exactly when its restriction along `ι` to ordinary test objects is a
sheaf. The restriction along `ι` of the precomposition of a sheaf on `JY` with
`Φ` is the precomposition with `quasiEtalePostcompose hf` of its restriction to
the ordinary site of `Y`. That restriction is a sheaf by the same criterion, and
the ordinary postcomposition is continuous.

## The constant sheaf and its pullback

`sheafPullbackIsoPushforward R hf ρX ρY hρ` identifies the sheaf pullback
`sheafPullback` of `SemilinearQuasiEtaleSmoothPullback` with Mathlib's
`Functor.sheafPushforwardContinuous` along `Φ` for these continuity instances.
Both functors precompose with the opposite of `Φ`, so the components are
identities.

`constantSheafPullbackIso R hf ρX ρY hρ` is a natural isomorphism, in the module,
from the constant sheaf for `JY` followed by `sheafPullback` to the constant
sheaf for `JX`. Since `Φ` is continuous and cocontinuous, Mathlib's
`pushforwardContinuousSheafificationCompatibility` identifies sheafification for
`JY` followed by pushforward along `Φ` with precomposition by the opposite of
`Φ` followed by sheafification for `JX`. A constant presheaf precomposed with
any functor is the constant presheaf, with identity components. The right Kan
extensions along the opposite of `Φ` that Mathlib's construction needs exist
because their index categories (structured arrows under an object of the
twisted site over `Y`) are essentially small, the twisted site over `X` being
essentially small and the one over `Y` locally small, and `ModuleCat R` has
limits of that size.

`toSheafify_constantSheafPullbackIso_inv_app_hom R hf ρX ρY hρ N` describes the
inverse of this isomorphism at a module `N` after the unit of sheafification
over `X`: it is the unit of sheafification over `Y` at the constant presheaf of
`N`, restricted along the opposite of `Φ`. This is Mathlib's
`toSheafify_pullbackSheafificationCompatibility` at the constant presheaf. The
identification of the constant presheaf with its precomposition by `Φ` has
identity components. Since a map out of a sheafification is determined after
the unit, the lemma pins down the isomorphism.

`discreteConstantSheafPullbackIso R hf ρX ρY hρ` is the same isomorphism for
smooth sheaves: the constant smooth sheaf functor of `ρY` followed by
`gSheafPullback` is isomorphic to the constant smooth sheaf functor of `ρX`.
The inclusion of discrete sheaves into all sheaves is fully faithful, and after
it both sides are those of `constantSheafPullbackIso`, so Mathlib's
`Functor.fullyFaithfulCancelRight` gives the isomorphism.

## Pullback on smooth cohomology with constant coefficients

`constantSmoothCohomologyPullback R hf ρX ρY hρ q` is a natural transformation
of functors from `ModuleCat R`. Its source sends a module \(N\) to
`smoothCohomology ρY R q` of the constant smooth sheaf of \(N\) on `Y`, and its
target sends \(N\) to `smoothCohomology ρX R q` of the constant smooth sheaf of
\(N\) on `X`. At \(N\) it is `smoothCohomologyPullback` at the constant smooth
sheaf of \(N\) on `Y`, followed by `smoothCohomology ρX R q` applied to the
component of `discreteConstantSheafPullbackIso` at \(N\).

## Étale maps over a fixed field after scalar extension

In this section `e : K ⟶ L` is an arrow of complete ultrametric fields, `hc` is
`CoefficientActionContinuityStatement`, `G` is a topological group acting on
`L` over `K` through `φ : G →* CoefficientAutomorphisms e` with continuous
orbit maps `hφ`, and `hE` is `GroundFieldExtensionEtaleStatement`. The arrow
`t : X' ⟶ X` is an arrow of Hausdorff compatible analytic spaces over `K`
(objects of `(fixedFieldHausdorffProperty K).FullSubcategory`), and `ht` states
that its saturation is étale. For an object `Z`, `ρE Z` is the action of `G` on
the coefficient-equivariant scalar extension
`(coefficientSemilinearExtension e hc G φ hφ).obj Z`. Both lift systems of
`ρE X` and `ρE X'` are assumed to have `HasFiniteEquivariantRefinements`.

`coefficientConstantSmoothCohomologyPullback R e hc G φ hφ hE t ht q` is
`constantSmoothCohomologyPullback` for the underlying arrow of
`(coefficientSemilinearExtension e hc G φ hφ).map t`. Its transfer hypothesis
is `quasiEtaleTransfer_coefficientSemilinearExtension_map` and its
equivariance hypothesis is `SemilinearGSpace.forget_map_comm`, both from the
module `FixedFieldEtaleQuasiEtaleTransfer`. It maps the smooth cohomology of
the constant smooth sheaf of \(N\) on the scalar extension of `X` to that on
the scalar extension of `X'`, naturally in \(N\).

## Scope

The module does not prove that these maps are compatible with identities and
composition of arrows. Such laws, together with the corresponding laws for
`smoothCohomologyPullback`, are needed to assemble the maps into a diagram over
the levels of a tower.

## Sources

M. Harris, *Galois properties of cohomological automorphic forms on GL(n)*,
J. Math. Kyoto Univ. 39-2 (1999), 299–318, printed p. 309 from (4.3) to
Proposition 4.4, and p. 310. Literature ID
`harris-1999-cohomological-automorphic-forms-525a222c4489ee9d`, SHA-256
`525a222c4489ee9d3fe86a52c6c17ffb30fcc7c31f24c16a64669e9615085b26`. Here
\(\ell\) is a rational prime and \(\mathcal{O}\) is the ring of integers of
\(L_\ell = L \otimes_{\mathbf{Q}} \mathbf{Q}_\ell\), where \(L\) is the
number field of definition of the coefficient representation (§3, printed
pp. 306–307); \(L_\ell\) is a product of the completions of \(L\) at the
places above \(\ell\), possibly with several factors. Further
\(\mathcal{O}_m = \mathcal{O}/\ell^m\mathcal{O}\). For a free
\(\mathcal{O}_m\)-module, Harris takes the corresponding constant étale sheaf on
the Shimura variety \(S(GG, X_{n-1})_{K(N,m)}\) of level \(K(N,m)\). The
abutment of the spectral sequence (4.4.1) is the étale cohomology of the base
change of that variety to an algebraic closure, and Harris states that the
spectral sequences are \(GG(\mathbf{A}_f^p)\)-equivariant as
\(K(N,m)^p\) varies.

This module proves less. Its maps are individual pullback maps on the model's
smooth cohomology with constant coefficients, for an arbitrary commutative
ring and module, on the Library's twisted compact-probe model, along one
equivariant arrow. The last section specializes them to the
coefficient-equivariant scalar extension of one étale map over a fixed field.
Identifying these maps with Harris's level maps requires a comparison between
the model's smooth cohomology and the geometric étale cohomology in
Proposition 4.4 that is compatible with pullback.

V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*
(unfinished manuscript, 1996), §1.2, pp. 3–5: the inverse image of a sheaf
along a morphism of spaces with operators and the functors
\(\Gamma_{X\{G\}}\) and \(H^q(X\{G\}, F)\). Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`.
