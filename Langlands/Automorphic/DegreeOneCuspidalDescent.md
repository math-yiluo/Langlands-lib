# Global descent in degree one with its local component

This module states and proves `Langlands.Automorphic.DegreeOneCuspidalDescentStatement`
(theorem `Langlands.Automorphic.degreeOneCuspidalDescent`), at all universe parameters
`{uF, uE, uV, uW}`.

## Statement

Let `E/F` be an extension of number fields with `Module.finrank F E = 1`, both adele
quotients being compact. Let `v` be a finite place of `F`, `w : FinitePlacesAbove E v` a
place of `E` above `v`, `T` a cuspidal operator realization of `GL_{r+1}` over `E` with unitary
central character (`HasUnitaryCentralCharacter T`), and `P` a spectral presentation of `T`
(factor universe `uW`) whose local component at `w` is irreducible. Then there are

* a cuspidal operator realization `S` of `GL_{r+1}` over `F` with unitary central character,
  such that `T.isoClass` is a weak base change of `S.isoClass`
  (`IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW}`);
* a spectral presentation `D` of `S` (factor universe `uV`) whose local component at `v` is
  irreducible and admissible;
* a topological group isomorphism `a : GL_{r+1}(F_v) ≃ₜ* GL_{r+1}(E_w)`,

such that `a g` is the image of the base change `BaseChange.baseChange F_v (F_v ⊗_F E) (r + 1) g`
under the `w`-component `F_v ⊗_F E → E_w` of `finiteTensorMap v`, and the local component of
`D` at `v` is equivalent (`Representation.Equiv`) to the local component of `P` at `w`
composed with `a`.

## Mathematical content

In degree one, `algebraMap F E` is a field isomorphism `e`, and the cusp over `F` is the
arithmetic pullback of `T` along `e`. This is the trivial case of base change: base change
along an isomorphism of fields is transport of structure. The pullback keeps the local
components, read through the completion isomorphism `F_v ≃ E_w` at the unique place `w`
above `v`. The statement records this in the form used at a place with one place above in the
spectral comparison of Arthur–Clozel (*Simple Algebras, Base Change, and the Advanced Theory
of the Trace Formula*, 1989, Chapter 1, §6.3(b)): the representation `Π_w ∘ (w-component of
finiteTensorMap v)` of `GL_{r+1}(F_v ⊗_F E)`, pulled back along the base change map
`GL_{r+1}(F_v) → GL_{r+1}(F_v ⊗_F E)`, is the local component of the descended cusp at `v`.

## Proof

**Places and completions.** `degreeOne_placeAbove_eq` shows that every place of `E` above
`v` is `finitePlaceEquiv e.symm v`, from the published `finitePlaceEquiv_under`,
`finitePlacesAbove_under` and `arithmeticPlace_inverse`. `degreeOne_completionMap_eq` shows
that at this place the completion map `FiniteExtension.completionMap v w` equals the inverse of
`finiteCompletionEquiv e.symm v`: both are continuous and agree on the dense image of `F`
(`HeightOneSpectrum.denseRange_algebraMap`, `DenseRange.equalizer`).

**The local isomorphism.** `degreeOneLocalEquiv e v n` is the entrywise topological isomorphism
`GL_n(F_v) ≃ₜ* GL_n(E_{w})`, `w = finitePlaceEquiv e.symm v`, given by
`BaseChange.generalLinearRingEquiv` of `(finiteCompletionEquiv e.symm v).symm`.
`degreeOneLocalEquiv_localInclusion` shows, through the published
`AdelicGLTransport.finiteEquiv_localInclusion_of_extends`, that the arithmetic transport
`AdelicGLTransport.finiteEquiv n e` of finite adelic groups carries the local inclusion at `v`
to the local inclusion at `w` composed with this isomorphism.

**Local components.** `degreeOne_localComponent_equiv_corresponding` applies the published
`CuspidalSpectralPresentation.nonempty_localComponent_equiv_of_arithmeticTransport` to a
presentation `D` of `T.arithmeticComap e` and the presentation `P` of `T`, with the arithmetic
transport `T.isArithmeticTransport_arithmeticComap e` and the compatibility of local inclusions
above. It gives an equivalence between the local component of `D` at `v`, composed with the
inverse of `degreeOneLocalEquiv`, and the local component of `P` at `w`, provided both are
irreducible. The general fact `degreeOneEquivCompMulEquiv` turns an equivalence
`ρ ∘ a⁻¹ ≃ τ` into an equivalence `ρ ≃ τ ∘ a`.

`degreeOne_localComponent_equiv_of_eq` states the same result for any prime `w'` of `E` above
`v` equal to `finitePlaceEquiv e.symm v`, with an isomorphism `a` that is the entrywise
completion map `F_v → E_{w'}`; its proof substitutes the equation and uses
`degreeOne_completionMap_eq`. `degreeOne_tensorComponent_baseChange` shows that the
`w`-component of `finiteTensorMap v` after the base change map is the entrywise completion map
`F_v → E_w` (from `finiteTensorMap_tmul`). Together with `degreeOne_placeAbove_eq` they give
`degreeOne_localComponent_equiv` for an arbitrary `w : FinitePlacesAbove E v`.

**A presentation irreducible everywhere.** A presentation of the pullback is needed whose
local components are irreducible at `v`. `CuspidalOperatorRealization.exists_presentation_irreducible_admissible`
gives, for any cuspidal operator realization over a number field with compact adele quotient,
a spectral presentation in any factor universe whose local components are irreducible and
admissible at every finite place: the published `cuspidalIrreducibleAdmissibleFiniteSliceExistence`
supplies a finite slice with irreducible admissible local components,
`CuspidalOperatorRealization.exists_presentation_of_finiteSlice` turns it into a presentation,
and `CuspidalSpectralPresentation.exists_small` moves it to the prescribed universe.

**Assembly.** `degreeOne_cuspidalDescent` takes `e = RingEquiv.ofBijective (algebraMap F E)`
(bijective by `Algebra.finrank_eq_one_iff_bijective_algebraMap`) and `S = T.arithmeticComap e`.
The unitary central character of `S` is `arithmeticComapUnitaryCentralCharacter`. The weak
base change is the published
`Unramified.CyclicStableDescentReduction.isWeakBaseChangeOf_arithmeticComap_of_finrank_eq_one`,
applied to the proved statements `Unramified.cuspidalSpectralAttachmentExistence` (in the factor
universes `uV` and `uW`) and `Unramified.cuspidalSpectralArithmeticComap`. The presentation `D`
and the local isomorphism come from the two previous paragraphs. `degreeOneCuspidalDescent` is
`degreeOne_cuspidalDescent` with the quantifiers of the statement.
