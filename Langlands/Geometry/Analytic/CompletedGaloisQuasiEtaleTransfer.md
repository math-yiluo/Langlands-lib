# Quasi-étale transfer along completed Galois scalar extension

Module `Langlands.Geometry.Analytic.CompletedGaloisQuasiEtaleTransfer`. The
declaration is in the namespace `Langlands.Analytic.SpaceOverField`.

## Setting

`p` is a prime and `F : Type u` is a finite extension of \(\mathbb Q_p\) with a
complete ultrametric norm extending the \(p\)-adic norm (`NormedAlgebra ℚ_[p] F`,
`FiniteDimensional ℚ_[p] F`, `IsUltrametricDist F`, `CompleteSpace F`).
`completedGaloisSemilinearExtension p F` (module `CompletedGaloisEquivariantSite`)
is a functor from `(fixedFieldHausdorffProperty (of F)).FullSubcategory`, the
compatible analytic spaces over `F` with Hausdorff underlying space, to
`SemilinearGSpace (Field.absoluteGaloisGroup F)`. It sends a space to its scalar
extension to the completed algebraic closure, with the continuous semilinear
action of the absolute Galois group of `F`. On an arrow `t`, the underlying arrow
of the extended map is by definition
`(scalarExtendedFunctor (completedFieldEmbedding p F)).map t.hom`, the scalar
extension of `t` along the isometric embedding of `F` into the completed
algebraic closure (module `CompletedGaloisEquivariantFunctor`).

`QuasiEtaleTransfer f` (module `VaryingFieldQuasiEtalePostcompose`) is the
hypothesis on an arrow `f` of `SpaceOverField` under which sheaves and smooth
semilinear `G`-sheaves on the compact-probe quasi-étale sites pull back along
`f`: composition with `f` preserves and reflects `varyingFieldQuasiEtale` test
arrows.

## Result

`quasiEtaleTransfer_completedGaloisSemilinearExtension_map hE t ht`. Let
`hE : GroundFieldExtensionEtaleStatement.{u, u, max u v}`, and let
`t : X' ⟶ X` be an arrow of `(fixedFieldHausdorffProperty (of F)).FullSubcategory`
whose image `(localizedSaturationFunctor (K := (of F).carrier)).map t.hom` on
saturated presentations is `etale`. Then
`QuasiEtaleTransfer (SemilinearGSpace.forget.map
((completedGaloisSemilinearExtension p F).map t))`.

The hypothesis `hE` says that change of ground field between complete
ultrametric fields preserves étale and quasi-étale arrows. The Library proves
it as `groundFieldExtensionEtale` (module `GroundFieldExtensionEtaleProof`).

## Proof

The underlying arrow of the extended map is, by definition,
`(scalarExtendedFunctor (completedFieldEmbedding p F)).map t.hom`. The theorem
`quasiEtaleTransfer_scalarExtendedFunctor_map` of
`FixedFieldEtaleQuasiEtaleTransfer` applies to this arrow, with the
embedding `completedFieldEmbedding p F`, the hypotheses `hE` and `ht`, and the
Hausdorff property `X'.property` of the source. The result is that theorem
read through the definition of `completedGaloisSemilinearExtension`, stated
for the maps of semilinear Galois spaces that the level maps of an analytic
tower give after scalar extension to the completed algebraic closure.

## Sources

- V. G. Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*
  (unfinished manuscript, 1996), literature ID
  `provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
  §1.2, pp. 3–5: inverse images along morphisms of spaces with operators.
  Example 1.2.1(ii), pp. 3–4, takes the scalar extension of a space over a
  non-Archimedean field to the completion of an algebraic closure, with the
  action of the Galois group.
- V. G. Berkovich, *Étale cohomology for non-Archimedean analytic spaces*,
  Publ. Math. IHÉS 78 (1993), Corollary 3.3.8, printed p. 63 (PDF p. 60), for
  preservation of étale morphisms under ground-field extension. Literature ID
  `berkovich-1993-etale-cohomology`.
