# The derived unit of condensed geometric-fibre descent from sheaf-level acyclicity

Module `Langlands.Correspondence.Laumon.CondensedGeometricFiberDerivedUnitOfSheafAcyclic`,
namespace `Langlands.Henniart.Laumon`.

## The theorem

`condensedGeometricFiberDerivedUnit_of_sheafAcyclic` proves

\[ \texttt{CondensedGeometricFiberSheafAcyclicStatement} \Longrightarrow
\texttt{CondensedGeometricFiberDerivedUnitStatement} . \]

The hypothesis (`Langlands.Correspondence.Laumon.CondensedGeometricFiberSheafAcyclic`) is about
constructible sheaves: for each constructible module object \(M\) on \(X_0\), the unit
\(M \to G_0(J_0 M)\) of `geometricFiberWeilLowerStarAdjunction Λ X.hom` is an isomorphism and
\(J_0 M\) is acyclic for the right adjoint
\(G_0 = \texttt{geometricFiberWeilLowerStarRightAdjoint}\ \Lambda\ \texttt{X.hom}\). The conclusion
(`Langlands.Correspondence.Laumon.CondensedGeometricFiberDerivedUnit`) is about complexes: there
is an additive right adjoint \(G\) of \(J_0\) such that the unit \(L \to RG(J L)\) of the derived
adjunction \(J \dashv RG\) is an isomorphism at every bounded constructible complex \(L\). The
proof takes \(G = G_0\) with the adjunction `geometricFiberWeilLowerStarAdjunction Λ X.hom`;
\(G_0\) is additive by the instance of
`Langlands.Correspondence.Laumon.GeometricFiberWeilRightAdjoint`.

Together with `weilRealizationFullyFaithful_of_condensedDerivedUnit`, the theorem shows that
`CondensedGeometricFiberSheafAcyclicStatement` implies `WeilRealizationFullyFaithfulStatement`
(`Langlands.Correspondence.Laumon.WeilRealizationLifting`).

## The proof

Let \(P\) be the property `Langlands.Adjunction.unitIsoLocus` of the derived adjunction
`(geometricFiberWeilLowerStarAdjunction Λ X.hom).mapDerivedCategoryRightDerivedAdjunction`:
an object \(L\) of the derived category of \(X_0\) has \(P\) when the unit
\(L \to RG_0(J L)\) is an isomorphism. The proof applies weil-conjectures' induction principle
`AlgebraicGeometry.ProEtale.prop_of_boundedConstructible`
(`WeilConjectures/SixFunctors/ProEtale/ModuleObject/Derived/BoundedConstructibleInduction.lean`):
a property of complexes of module objects that holds for zero objects, is closed under
isomorphisms, shifts and extensions (distinguished triangles), and holds for every constructible
module object placed in degree \(0\), holds for every bounded constructible complex. Its
hypotheses are checked as follows.

- Zero objects, isomorphisms, shifts and extensions: `unitIsoLocus_of_isZero`,
  `ObjectProperty.prop_of_iso` with the instance `IsClosedUnderIsomorphisms`,
  `unitIsoLocus_shift` and `unitIsoLocus_ext₂` of
  `Langlands.CategoryTheory.TriangulatedAdjunctionUnitIso`. They apply because \(J\), the functor
  induced by the exact functor \(J_0\) on derived categories, is a triangulated functor.
- Constructible sheaves: for a constructible \(F\), the hypothesis gives that the unit of
  `geometricFiberWeilLowerStarAdjunction Λ X.hom` is invertible at \(F\) and that \(J_0 F\) is
  \(G_0\)-acyclic. Then
  `Langlands.Adjunction.unitIsoLocus_mapDerivedCategoryRightDerivedAdjunction_singleFunctor`
  (`Langlands.CategoryTheory.DerivedAdjunctionUnitSingle`) shows that the derived unit is
  invertible at \(F[0]\). Its hypotheses on the categories (abelian, with derived categories;
  enough injectives, injective resolutions and K-injective resolutions in the category of pairs)
  and on \(J_0\) (additive and exact) are found by instance search.

Like the modules of its hypothesis and conclusion, the module removes the instances
`CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived` from instance search.

The declarations of weil-conjectures used here are those of commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`.
