# Properties of the canonical extension along a retraction

Module `Langlands.Correspondence.Laumon.CanonicalExtensionProperties`, namespace
`Langlands.Henniart.Laumon`. Fix an end `e` and a continuous homomorphism
`r : π₁(𝔾_m, gmEndPoint k e) → Gal(Ω/K)` (`K = endField k`, `Ω = endGenericClosure k`). The
module proves the properties of `canonicalExtension k ℓ e r hr V hV`. Each one assumes only
the property of `r` it uses. For a Katz–Gabber retraction (`IsKatzGabberRetraction`) these
properties are its fields. The kernel conditions follow from the third clause of
`KatzGabberRetractionStatement`. The source is Laumon (1987), Théorème (2.2.2.2) and the
paragraph after it, p. 157, and Katz (1986), (1.5.3)–(1.5.7), pp. 84–86. The proofs use the stalk
identification `canonicalExtensionStalkEquiv` and its compatibility
`canonicalExtensionStalkEquiv_monodromy` with `V ∘ r`.

- `canonicalExtension_localMonodromy`: if `r` retracts `gmLocalMonodromy k e`, the local
  monodromy at `e` is equivalent to `V` (`localMonodromyEquivOfStalkEquiv`).
- `canonicalExtension_monodromy_of_mem_ker`: the kernel of `r` acts trivially on the stalk.
- `canonicalExtension_isTameLisseAt`: if `r` is trivial on the kernel of the quotient
  classifying the covers tame at `e.opposite`, the canonical extension is tame at `e.opposite`
  (`isTameLisseAt_opposite_of_coverKernel`).
- `canonicalExtension_special`: if the special cover kernel is contained in the kernel of `r`,
  the canonical extension is special.
- `nonempty_iso_canonicalExtension` (uniqueness): suppose `r` retracts `gmLocalMonodromy k e` and
  its kernel is contained in the special cover kernel. Let `F` be a special lisse sheaf whose
  local monodromy at `e` is equivalent to `V`. Then `F` is isomorphic to the canonical
  extension. For every `g`, the element `g⁻¹ · gmLocalMonodromy k e (r g)` lies in the kernel of
  `r`, so `g` and `gmLocalMonodromy k e (r g)` act alike on the stalk of `F`. The local stalk
  identification (`stalkEquiv_of_localMonodromyEquiv`) therefore carries the monodromy of `F` to
  `V ∘ r`.
- `canonicalExtension_finite_geometric`: suppose `r` maps the geometric fundamental group into
  the inertia group and the inertia group acts on `V` through a finite set of operators. Then
  the geometric fundamental group acts on the stalk through the conjugates of these operators.
- `gmStalkMap_canonicalExtensionMap`, `canonicalExtensionStalkEquiv_gmStalkMap`: the stalk map of
  `canonicalExtensionMap` is the intertwiner under the stalk identifications. This is the
  defining property of the choice made by fullness.
- `eq_canonicalExtensionMap`: a morphism with this stalk map is `canonicalExtensionMap`, by
  faithfulness of the stalk (`ext_of_lisseStalkMap`).
- `canonicalExtensionMap_shortExact`: a short exact sequence of representations gives a short
  exact sequence of canonical extensions (`shortExact_of_stalkEquiv`, module
  `Langlands.Sheaf.LisseStalkDetection`).
- `canonicalExtension_tensor`: `V ⊗ W` is continuous (`isLadicContinuous_tprod`), the tensor
  product of the canonical extensions is lisse, and the canonical extension of `V ⊗ W` is
  isomorphic to it (`nonempty_iso_lisseTensor`, module `Langlands.Sheaf.LisseTensorMonodromy`).
- `canonicalExtension_upperStar_gmStructure` (constant twists): let `L` be a lisse sheaf on
  `Spec k`. The local monodromy `V` of its pullback to the punctured end trait is continuous
  (`isLadicContinuous_fieldMonodromyRepresentation` with `fieldGaloisToAut_isHomeomorph`).
  Suppose the kernel of `r` lies in the special cover kernel, and the special cover kernel lies
  in the geometric fundamental group (for finite `k`,
  `coverKernel_specialCover_le_gmGeometricSubgroup`). Then the canonical extension of `V` is
  isomorphic to the pullback of `L` to `𝔾_m`. The pullback is special
  (`rep_upperStar_gmStructure_of_mem_gmGeometricSubgroup`) and its local monodromy is `V`
  (`fieldMonodromyEquivUpperStarGmStructure`), so uniqueness applies.

All declarations depend only on `propext`, `Classical.choice` and `Quot.sound`.
