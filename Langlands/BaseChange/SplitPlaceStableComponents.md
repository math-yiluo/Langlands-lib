# Local components of a stable cusp at the coordinates of a split place

Module `Langlands.BaseChange.SplitPlaceStableComponents`, namespace `Langlands.BaseChange`.
It contains

- the proposition `SplitPlaceStableComponentsStatement.{u, v, uW}` and its proof
  `splitPlaceStableComponents`;
- `splitCoordinateComponent p P ι i`: the local component of the presentation `P` at the place
  `ι i`, read on `GL_{r+1}(K_p)` through the completed inclusion `K_p → L_{ι i}`;
- `finiteTensorMap_congr_apply`: the `w`-component of `finiteTensorMap p` after `id ⊗ σ` is
  the completed transport `finiteCompletionEquiv σ w` of the component at the place
  `finitePlaceEquiv σ w`;
- `finitePlaceEquiv_placeEnumeration`: in the completion coordinates of a split place,
  `finitePlaceEquiv σ (ι i) = ι (i + 1)`;
- `nonempty_localComponent_comp_algebraMap_equiv`: for a `σ`-stable class, the local
  components at `w` and at `finitePlaceEquiv σ w`, read on `GL_{r+1}(K_p)`, are equivalent;
- `fin_rel_of_finRotate`: an equivalence relation on `Fin l` relating each `finRotate l i`
  to `i` is total;
- `nonempty_localComponent_comp_algebraMap_equiv_of_split`: the coordinatewise equivalences.

The `AddCommGroup` instances on the form spaces and local carriers are the constants of
`Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonStatement`, made local.

## Statement

Let `K : Type u` and `L : Type v` be number fields, `L` with compact adele quotient, `p` a
finite place of `K` and `σ : L ≃ₐ[K] L`. Suppose `L` is cyclic-shift split at `p`
(`TraceFormula.IsCyclicShiftSplit K L K_p σ l`). Let `T` be a cuspidal operator realization of
`GL_{r+1}` over `L` whose class is `σ`-stable (`T.isoClass.IsGaloisStable σ`), and `P` a
spectral presentation of `T` (factor universe `uW`) whose local components at all places above
`p` are irreducible. Then there are an enumeration `ι : Fin l ≃ FinitePlacesAbove L p` and an
isomorphism `Θ : K_p ⊗_K L ≃ₐ[K_p] K_p^l` such that:

- the coordinates of `Θ` are the actual completions (`finiteTensorMap p y (ι i)` is the image
  of `Θ y i` under the completed inclusion), and `Θ` carries `id ⊗ σ` to
  `splitCyclicShift K_p l`, as in `SplitPlaceCompletionCoordinatesStatement`;
- for all `i`, `j`, the representations `splitCoordinateComponent p P ι i` and
  `splitCoordinateComponent p P ι j` of `GL_{r+1}(K_p)` are equivalent
  (`Representation.Equiv`).

So at a split place the local components of a `σ`-stable cusp are all one representation
`π` of `GL_{r+1}(K_p)` read in the actual coordinates. Arthur–Clozel 1989, Chapter 1, §5
(printed p. 48), writes `G(E) = G(F) × ⋯ × G(F)` at a completely split place, with `σ`
acting by the cyclic shift. In §6.3(b) (printed p. 57), the `σ`-stability of the global cusp
`Π` gives `Π_{v₂} ≅ (π_{v₂})^{⊗ℓ}` at a split place. This statement is the arithmetic part of
that identification for the components of a global `σ`-stable cusp.

## Proof

**Transport of tensor components.** For `y = a ⊗ b`, the `w`-component of `(id ⊗ σ) y` is
`ι_w(a) · σ(b)`. The completed transport `c = finiteCompletionEquiv σ w`, applied to the
component `ι_{w'}(a) · b` at `w' = finitePlaceEquiv σ w`, gives the same thing. This uses
`finiteCompletionEquiv_completionMap` (`c` fixes the completed inclusion of `K_p`) and
`finiteCompletionEquiv_coe`. The general case follows by additivity
(`finiteTensorMap_congr_apply`).

**The places in coordinates.** Let `j = ι⁻¹(w')` with `w = ι i`. Comparing coordinates, for
every `y` one gets `Θ y (i + 1) = Θ y j`:

- the left side comes from the shift property of `Θ`;
- the right side comes from the previous paragraph and `c ∘ ι_{w'} = ι_w` on `K_p`.

Applying this to `y = Θ⁻¹ (Pi.single j 1)` shows `j = i + 1`
(`finitePlaceEquiv_placeEnumeration`).

**Components along `σ`.** `σ`-stability is arithmetic transport of `T` to itself along
`σ.toRingEquiv` (`IsoClass.isArithmeticTransport_isoClass_iff`). The published
`CuspidalSpectralPresentation.nonempty_localComponent_equiv_of_arithmeticTransport` is applied
with the entrywise completed transport `AdelicGLTransport.localEquiv` and
`AdelicGLTransport.finiteEquiv_localInclusion`. It gives an equivalence
`Π_{w'} ∘ a⁻¹ ≃ Π_w`. Since `a⁻¹ ∘ ι_w = ι_{w'}` entrywise on `GL_{r+1}(K_p)` (again by
`finiteCompletionEquiv_completionMap`), the same linear equivalence intertwines
`Π_{w'} ∘ ι_{w'}` and `Π_w ∘ ι_w` (`nonempty_localComponent_comp_algebraMap_equiv`).

**All coordinates.** By the two previous paragraphs, the component at `ι (i + 1)` is equivalent
to the component at `ι i`. Equivalence of representations is reflexive, symmetric and
transitive. For `l ≥ 2`, `finRotate l` is a cycle whose support is everything
(`isCycle_finRotate_of_le`, `support_finRotate_of_le`), so every `j` is an iterate of every
`i` (`Equiv.Perm.IsCycle.exists_pow_eq`). For `l ≤ 1` there is at most one coordinate
(`fin_rel_of_finRotate`). `splitPlaceStableComponents` combines this with
`splitPlaceCompletionCoordinates`.
