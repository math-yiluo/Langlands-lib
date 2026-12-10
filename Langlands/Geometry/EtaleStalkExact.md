# Exactness of étale module sheaves at geometric stalks

The module `Langlands.Geometry.EtaleStalkExact` checks properties of étale sheaves of
\(R\)-modules on a scheme \(X\) (`EtaleDerivedSections.ModuleSheaf X R`) on the stalks at the
geometric points `EtaleGodement.geometricPoint X x`, one for each point \(x\) of \(X\). Each is
the geometric point over \(x\) given by a separable closure of the residue field.

- `stalk R x` is the stalk functor `(EtaleGodement.geometricPoint X x).sheafFiber` with values
  in `ModuleCat R`.
- `isZero_of_geometricPoint_stalks`: a sheaf whose stalks at all these points are zero is zero.
  The identity and the zero morphism of the sheaf agree on every stalk. The stalk functors are
  jointly faithful (`EtaleGodement.fibers_jointlyFaithful`), so the identity is zero.
- `exact_of_geometricPoint_stalks`: a short complex of sheaves is exact if its image under every
  stalk functor is exact. Stalk functors preserve homology (`ShortComplex.mapHomologyIso`), so
  the homology of the complex has zero stalks and is zero.
- `epi_of_geometricPoint_stalks`: a morphism of sheaves is an epimorphism if it is surjective on
  every stalk. Stalk functors preserve cokernels, so the cokernel has zero stalks and is zero.

## Mathematical origin

This is the standard principle that exactness of étale sheaves can be checked on the stalks at
geometric points (see Milne, *Étale Cohomology*, Chapter II,
`milne-1980-etale-cohomology`). Here it is derived from the joint faithfulness of the stalks at
the points `EtaleGodement.geometricPoint X x`, as proved in the module
`Langlands.Geometry.EtaleGodement`.
