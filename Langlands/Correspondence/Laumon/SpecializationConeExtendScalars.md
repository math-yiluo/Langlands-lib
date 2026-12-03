# Derived extension of scalars on specialization cone triangles

For morphisms of schemes \(i:S\to T\) and \(j:G\to T\) with \(j\) weakly étale, take the
functorial derived cone triangle of the specialization unit \(Li^* \to Li^*Rj_*Lj^*\).
For a morphism of condensed coefficient rings \(a:\Lambda\to\Lambda'\),
`specializationConeExtendScalars` takes the inverse mate of the inverse of the restriction
isomorphism for this triangle, using the adjunction between derived extension and restriction
of scalars on \(T\) and the induced adjunction on triangles on \(S\).

On the first vertex this gives the pullback comparison with derived extension of scalars.
On the second it gives the pasting of that comparison for \(i\), the direct-image comparison for
\(j\), and the pullback comparison for \(j\). The proof evaluates the mate at each vertex and
uses the corresponding formulas for restriction of scalars. The direct-image comparison is
identified by taking mates first for pullback and pushforward and then for extension and
restriction of scalars. Neither calculation requires flatness of \(a\).

These constructions use the functorial specialization cone of the unit and the derived
coefficient comparisons in `DerivedRestrictionPushforward` and
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.NonFlatPullCube`.
