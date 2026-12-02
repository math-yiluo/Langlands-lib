# Inverse image of étale sheaves along scalar extension with a coefficient action

All declarations are in the namespace `Langlands.Analytic.SpaceOverField`.

Let \(X\) be a Hausdorff analytic space over a complete ultrametric field
\(K\), \(e : K \to L\) an isometric embedding, and \(G\) a topological group
acting on \(L\) by isometric automorphisms over \(K\) with continuous
orbits. The scalar extension \(X_L\) carries the induced action of \(G\).
This module constructs the functors that take an étale sheaf of modules on
\(X\) to its inverse image on \(X_L\) with the action of \(G\): first on the
equivariant étale site of \(X_L\), then on the twisted étale and twisted
compact-probe quasi-étale sites of the underlying space of \(X_L\). It is
the analogue, for an arbitrary coefficient action, of the module
`CompletedGaloisInverseImage`, whose case is the completed algebraic
closure of a finite extension of \(\mathbf Q_p\) with its absolute Galois
group.

## Setting

Every declaration takes the data of the module
`CoefficientSemilinearEtaleContinuity`: `e : K ⟶ L` in
`CompleteUltrametricField.{u}`, `hc : CoefficientActionContinuityStatement.{u, v, z}`
(proved in the Library as `coefficientActionContinuityStatement`), a
topological group `G : Type z`, `φ : G →* CoefficientAutomorphisms e` with
continuous orbit maps `hφ`, `hE : GroundFieldExtensionEtaleStatement.{u, u, max u v}`
(proved in the Library as `SaturatedAtlasPresentation.groundFieldExtensionEtale`),
and `X` in `(fixedFieldHausdorffProperty.{u, v} K).FullSubcategory`. In
addition, `R` is a commutative ring in the universe
`max (u + 1) (v + 1) z w`, and the coefficients are
`ModuleCat.{max (u + 1) (v + 1) z w} R`.

Write \(X_{\mathrm{ét}}\) for `FixedFieldHausdorffSite etale X` with
`fixedFieldHausdorffTopology etale X`, \(Y\) for
`(coefficientSemilinearExtension e hc G φ hφ).obj X`, the scalar extension
with its action as a `SemilinearGSpace.{u, v} G`, and \(\varepsilon\) for
the continuous functor `coefficientEtaleExtension e hc G φ hφ hE X` from
\(X_{\mathrm{ét}}\) to `SemilinearEquivariantEtaleSite Y`.

## Declarations

`coefficientEtaleExtension_hasLeftKanExtension` says that every presheaf of
modules on \(X_{\mathrm{ét}}\) has a left Kan extension along
\(\varepsilon^{\mathrm{op}}\), expressed by `HasLeftKanExtension`. The
proof constructs it pointwise using module colimits. At each target test
object the indexing category `CostructuredArrow` is small in the module
universe.

`coefficientEtaleDirectImage` sends a sheaf on the equivariant étale site of
\(Y\) to its composite with \(\varepsilon^{\mathrm{op}}\), a sheaf on
\(X_{\mathrm{ét}}\) by `coefficientEtaleExtension_isContinuous`: its sections
over a test object \(U\) are the sections over the scalar extension \(U_L\)
with its action.

`coefficientEtaleEquivariantInverseImage` forgets a sheaf on
\(X_{\mathrm{ét}}\) to a presheaf, left Kan extends along
\(\varepsilon^{\mathrm{op}}\), and sheafifies with the Library lemma
`semilinearEquivariantEtale_hasSheafify`. The value at an equivariant test
object \(V \to Y\) before sheafification is the colimit of the sections
over \(U\), over the opposite of the category of equivariant arrows
\(V \to U_L\) over \(Y\), with `U ⟶ X` an étale test object.

`coefficientEtaleEquivariantAdjunction` is Mathlib's
`sheafAdjunctionContinuous` for \(\varepsilon\): the inverse image is left
adjoint to the direct image.

`coefficientEtaleInverseImage` is the equivariant inverse image followed by
`semilinearEtaleInverseImage` (module `SemilinearInverseImage`), with
values in sheaves on `TwistedOver varyingFieldEtale ρ` for
`varyingFieldTwistedEtaleTopology ρ`, where `ρ` is `Y.obj.ρAut`.

`coefficientCompactProbeInverseImage` is the equivariant inverse image
followed by `semilinearEquivariantEtaleToCompactProbeInverseImage` and
`semilinearQuasiEtaleInverseImage`, with values in sheaves on
`TwistedOver varyingFieldQuasiEtale ρ` for
`varyingFieldTwistedQuasiEtaleTopology ρ`, the compact Hausdorff probe
topology of the Library.

## Scope

The module does not prove that the inverse images are exact, that the unit
or counit of the adjunction is an isomorphism, or that the sheaves produced
on the twisted sites are discrete for the topology of \(G\). The site
\(X_{\mathrm{ét}}\) has only Hausdorff test objects.

## Sources

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, retained
`Equish_1996` manuscript, printed and PDF pagination agree. Section 1.1,
pp. 1–3: analytic spaces with operators and their morphisms; §1.2, p. 3:
the equivariant étale site, and the direct image and inverse image of
sheaves for the morphism of étale sites given by a morphism of spaces with
operators. The scalar extension \(X_L\) with the action of \(G\), mapping to
\(X\) with the trivial group, is such a morphism; Example 1.2.1(ii),
pp. 3–4, is the case of the completed algebraic closure with its Galois
group. Section 1.2 evaluates the direct image on the base changes of test
objects and defines the inverse image by sheafifying the colimit over the
opposite of the category of arrows into those base changes; here the base
changes are the scalar extensions \(U_L\), and the inverse image is the
sheafified pointwise left Kan extension along the continuous site functor.
Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.
