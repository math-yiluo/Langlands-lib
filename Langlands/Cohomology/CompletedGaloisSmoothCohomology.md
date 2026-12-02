# Smooth Galois cohomology of étale sheaves after completed scalar extension

All declarations are in the namespace `Langlands.Analytic.SpaceOverField`.

Let \(F\) be a finite extension of \(\mathbf Q_p\), \(C\) the completion of
an algebraic closure of \(F\), \(\mathrm{Gal}\) the absolute Galois group of
\(F\) with its Krull topology, and \(X\) a Hausdorff analytic space over
\(F\) with scalar extension \(\widehat X\) to \(C\). For an étale sheaf of
modules \(\mathcal F\) on \(X\), this module defines the smooth sheaf on
\(\widehat X\) obtained from the inverse image of \(\mathcal F\) with its
Galois action, its derived smooth global sections as smooth
representations of \(\mathrm{Gal}\), and the comparison with the
cohomology of the underlying sheaf on \(\widehat X\).

## Setting

The setting is that of the module `CompletedGaloisInverseImage`:

- `p` is a prime and `F : Type u` is a complete ultrametric normed field
  that is a finite-dimensional normed \(\mathbf Q_p\)-algebra.
  \(\mathrm{Gal}\) is `Field.absoluteGaloisGroup F`, a type in universe
  `u` with Mathlib's Krull topology.
- `X` is an object of
  `(fixedFieldHausdorffProperty.{u, v} (of F)).FullSubcategory`: a
  compatible analytic presentation over `F` whose underlying space is
  Hausdorff.
- `hE : GroundFieldExtensionEtaleStatement.{u, u, max u v}` is an argument
  of every declaration, as in `CompletedGaloisInverseImage`, because the
  inverse image depends on it. The Library proves it as
  `SaturatedAtlasPresentation.groundFieldExtensionEtale`.
- `R` is a commutative ring in the universe `max (u + 1) (v + 1) w`, and
  the coefficients are `ModuleCat.{max (u + 1) (v + 1) w} R`.
- The étale sheaves on \(X\) are the sheaves on
  `FixedFieldHausdorffSite etale X` for `fixedFieldHausdorffTopology etale X`
  (Hausdorff étale test objects, jointly surjective families).

Write `ρ` for `((completedGaloisSemilinearExtension p F).obj X).obj.ρAut`,
the action of \(\mathrm{Gal}\) on \(\widehat X\). By construction of
`completedGaloisSemilinearExtension`, the underlying space of
\(\widehat X\) is Hausdorff and the action satisfies
`IsContinuousSemilinearAction`. The twisted compact-probe site is
`TwistedOver varyingFieldQuasiEtale ρ` with
`varyingFieldTwistedQuasiEtaleTopology ρ`, and the smooth sheaves are
`SemilinearQuasiEtaleGSheaf ρ`, the discrete sheaves of
`semilinearCompactLiftSystem ρ`. Their definition and their relation to
Berkovich's \(G\)-sheaves are described on the pages of
`SemilinearCompactProbeSheaves` and
`Cohomology.SemilinearQuasiEtaleGlobalComparison.Statement`.

## Refinement hypothesis

`completedGaloisCompactLiftSystem_hasFiniteEquivariantRefinements p F hE X hLift hComp`
takes
`hLift : SemilinearCompactQuasiEtaleActionLiftStatement ρ` (every compact
Hausdorff quasi-étale test carries a lift of the action of an open
subgroup, and two lifts agree on some open subgroup) and
`hComp : SemilinearCompactQuasiEtaleLiftCompatibilityStatement ρ` (arrows
between compact tests intertwine lifts on some open subgroup). It
concludes that `semilinearCompactLiftSystem ρ` has finite equivariant
refinements for `varyingFieldTwistedQuasiEtaleTopology ρ`. It applies the
Library theorem `semilinearCompactLiftSystem_hasFiniteEquivariantRefinements`
with the Hausdorff and continuity properties of \(\widehat X\). The Library
states `hLift` and `hComp` and does not prove them.

The remaining three declarations take an instance `refinements` of this
refinement property, however it is obtained. They do not take `hLift` or
`hComp`.

## Declarations

`completedGaloisSmoothInverseImage p F hE X R` is a functor from étale
sheaves on \(X\) to `SemilinearQuasiEtaleGSheaf ρ`. It is the composite of
`completedGaloisCompactProbeInverseImage p F hE X R` (the inverse image to
the twisted compact-probe site of \(\widehat X\)) and the discrete part
`discreteCoreflector` of `LocalActionDiscretePart`. The discrete part of a
sheaf consists of the sections whose restrictions along all arrows from
compact Hausdorff tests with an admissible lift are fixed by some open
subgroup of the acting subgroup. It is a subsheaf because the lift system
has finite equivariant refinements, and it is right adjoint to the
inclusion of discrete sheaves (`discreteAdjunction`).

`completedGaloisSmoothCohomology p F hE X R q` is
`completedGaloisSmoothInverseImage` followed by `smoothCohomology ρ R q` of
`Cohomology.SemilinearQuasiEtaleGlobalComparison.Statement`: the `q`-th
right derived functor of smooth global sections, computed with injective
resolutions in the abelian category of smooth sheaves. Its values are in
`SmoothRep.{max (u + 1) (v + 1) w, u, max (u + 1) (v + 1) w} R Gal`.

`completedGaloisSmoothCohomologyComparison p F hE X R q` is the natural
transformation from `completedGaloisSmoothCohomology q` followed by
`SmoothRep.toRep` to `completedGaloisSmoothInverseImage` followed by
`restrictedCohomologyRep ρ R q`. It is `globalRepComparison ρ R q`
whiskered by the smooth inverse image. The Library's
`restrictedCohomologyForgetIso` identifies the underlying module of
`restrictedCohomologyRep q` with the `q`-th derived functor of sections
over \(\widehat X\) of the restriction to the ordinary compact-probe
quasi-étale site.

## Scope

The module does not prove that the inverse image
`completedGaloisCompactProbeInverseImage` takes values in smooth sheaves,
so the discrete part is applied. In the source the inverse image is
already a \(G\)-sheaf (Theorem 1.4.2 below), in which case the discrete
part changes nothing. It does not prove that the comparison is an
isomorphism, and it does not identify these groups with Berkovich's
\(H^q(\widehat X\{\mathrm{Gal}\}, \cdot)\) or with étale cohomology of the
scalar extension; the page of
`Cohomology.SemilinearQuasiEtaleGlobalComparison.Statement` lists what
such an identification requires.

## Sources

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, retained
`Equish_1996` manuscript, printed and PDF pagination agree.
Example 1.2.1(ii), pp. 3–4: the morphism \(\widehat X(\mathrm{Gal}) \to X\)
and its inverse image. Section 1.2, pp. 4–5: the functor
\(\Gamma_{X\{G\}}(\mathcal F) = \varinjlim_N \mathcal F(X_{G/N}(G))\) to
discrete \(G\)-sets and its derived functors \(H^q(X\{G\}, \mathcal F)\).
Definition 1.4.1, pp. 7–8: \(G\)-sheaves, whose sections over compact
quasi-étale tests have open stabilizers. Theorem 1.4.2, p. 8: the inverse
image along \(b : X \to X(G)\) is an equivalence onto \(G\)-sheaves. The
smooth cohomology here is the derived functor of smooth global sections on
the Library's model of \(G\)-sheaves, applied to the inverse image along
the morphism of Example 1.2.1(ii); this composite is a construction of the
Library, not a numbered definition of the source. Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.
