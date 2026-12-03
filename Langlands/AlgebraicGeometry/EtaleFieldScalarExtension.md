# Exact scalar extension of étale sheaves over fields

Let \(\varphi : K \to L\) be a homomorphism of fields, both in universe `u + 1`, and let
\(X\) be a scheme. `Etale.sheafExtendScalars φ X` is extension of scalars
\(F \mapsto L \otimes_K F\) on étale sheaves of \(K\)-modules on \(X\). It is the
sheafification of sectionwise extension of scalars. This module shows that its left
derived functor agrees with the ordinary functor on sheaves placed in degree zero.

## Contents

- `preservesFiniteLimits_etaleFieldScalarExtension φ X`: `Etale.sheafExtendScalars φ X`
  preserves finite limits.
- `etaleFieldScalarExtensionSingleIso φ X F`: for an étale sheaf \(F\) of \(K\)-modules on
  \(X\), an isomorphism
  \[
  L(\mathrm{ext}_\varphi)(F[0]) \cong (L \otimes_K F)[0]
  \]
  in the derived category of étale sheaves of \(L\)-modules. Here \((-)[0]\) is
  `DerivedCategory.singleFunctor _ 0` and \(L(\mathrm{ext}_\varphi)\) is
  `(Etale.sheafExtendScalars φ X).leftDerivedFunctor`.
- `etaleFieldScalarExtensionUpperStarSingleIso φ g F`: for a morphism \(g : Y \to X\) and
  \(F\) as above, an isomorphism
  \[
  L(\mathrm{ext}_\varphi)\bigl((g^*F)[0]\bigr) \cong \bigl(g^*(L \otimes_K F)\bigr)[0],
  \]
  where \(g^*\) is the inverse image `Etale.upperStar` of étale sheaves.
- `EtaleFieldScalarExtensionSingleStatement φ` states that the first isomorphism exists
  for every scheme and every sheaf. `etaleFieldScalarExtensionSingle φ` proves it.

## Proofs

Over a field, extension of scalars of modules preserves finite limits, because every
\(K\)-module is flat. The pinned `DerivedCategory.fieldExtendScalarsLimits` gives this
for `ModuleCat.extendScalars φ`. Postcomposition with it then preserves finite limits of
presheaves, since limits of presheaves are computed objectwise. Sheafification
`presheafToSheaf` preserves finite limits. The forgetful functor from sheaves to
presheaves preserves all limits. Unfolding `Etale.sheafExtendScalars` as
`Sheaf.composeAndSheafify`, the composite of these three functors preserves finite
limits.

Extension of scalars is a left adjoint, so it also preserves finite colimits, and it is
therefore exact. For an exact functor `Functor.leftDerivedFunctorIsoMapDerivedCategory`
identifies the left derived functor with the functor induced on derived categories.
`Functor.mapDerivedCategorySingleFunctor` identifies the induced functor on a complex in
degree zero with the complex in degree zero of the image. Their composite is
`etaleFieldScalarExtensionSingleIso`.

For the inverse image version, apply `etaleFieldScalarExtensionSingleIso` on \(Y\) to
\(g^*F\). Then use `Etale.sheafExtendScalarsCompUpperStarIso φ g`, which identifies
\(g^*(L \otimes_K F)\) with \(L \otimes_K g^*F\), inside the degree-zero complex.

## Use

`GeometricCompactResidueModelStatement` in `Langlands.Correspondence.Laumon.GeometricCompactResidueModel`
assumes an isomorphism from the left derived extension of an étale complex \(B\)
along `integralResidueCoefficientMap ℓ E φ` to the pullback of a sheaf \(G\) placed in
degree zero. Let \(B\) be isomorphic to \((p^*F)[0]\) for an étale sheaf \(F\) of
residue field modules on \(Y\), where \(p\) is `f.geometricFiberProj`. Suppose also
\(L \otimes_K F \cong G\). Then `etaleFieldScalarExtensionUpperStarSingleIso`, composed
with these two isomorphisms, supplies that hypothesis.

## Origin

The results are standard consequences of flatness of field extensions and exactness of
sheafification. The proofs reuse the pinned facts named above. The
derived categories use the Grothendieck abelian structure
`HasDerivedCategory.ofIsGrothendieckAbelian`, given local priority as in
`Langlands.Correspondence.Laumon.GeometricCompactResidueModel`.
