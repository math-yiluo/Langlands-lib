# Proof: archimedean translates lie in the Hilbert-band closure of the source

Module `Langlands.Automorphic.CuspidalBandOrbitClosureProof`. The theorem

```lean
theorem Langlands.Automorphic.cuspidalBandOrbitClosure :
    CuspidalBandOrbitClosureStatement.{u}
```

proves `Langlands.Automorphic.CuspidalBandOrbitClosureStatement` (module
`Langlands.Automorphic.CuspidalBandOrbitClosure`) at an arbitrary universe `u`, with no
hypotheses. Unfolded, the statement is

```lean
∀ (F : Type u) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
    (r : ℕ) (T : CuspidalOperatorRealization F r),
    Langlands.ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter T →
      ∀ (g : InfiniteAdelicGL F (r + 1)) (f : T.Space),
        OperatorDeterminantSlice.translatedToL2 T.realization T.cuspidal
          (AdelicGL.ofInfinite F (r + 1) g) f ∈ OperatorDeterminantSlice.sourceBandClosure T
```

In words: let `T` be an actual cuspidal operator realization of `GL_{r+1}` over a number field
`F` (with the compact `AdeleQuotient F` convention) whose central character is unitary. For
every archimedean element `g` and every original vector `f` of `T`, the right translate of `f`
by `g`, taken as a vector of the determinant-band space `Lp ℂ 2`, lies in
`sourceBandClosure T`, the Hilbert-norm closure of the band image of all original vectors.

## Proof as implemented

The proof is a single term:

```lean
cuspidalBandOrbitClosureReduction cuspidalHilbertOrbitCoefficient
```

It applies two Library theorems.

1. `cuspidalBandOrbitClosureReduction` (module
   `Langlands.Automorphic.CuspidalBandOrbitClosure`) proves
   `CuspidalBandOrbitClosureReductionStatement.{u}`, the implication
   `CuspidalHilbertOrbitCoefficientStatement.{u} → CuspidalBandOrbitClosureStatement.{u}`.
   Its proof is `cuspidalBandOrbitClosure_of_coefficients`. Fix a band `L²` vector `w` that
   is orthogonal to the band image of every original vector. The coefficient premise makes
   the scalar coefficient of `w` at each original vector a smooth, jointly finite function on
   the archimedean group. Its value at an archimedean element `g` is the coefficient integral
   `∫ ⟪w(q), f(q · g)⟫` over the band, which `inner_translatedToL2_left` identifies with the
   inner product of `w` and the band vector of the translate of `f` by `g`. The coefficient
   map intertwines the enveloping actions. At each
   standard compact element the coefficients of all enveloping derivatives vanish, because
   compact translation keeps a vector in the source. Joint-finite analyticity, the enveloping
   zero-jet theorem, analytic component uniqueness and compact component coverage then make
   the coefficient vanish at every archimedean element. The lemma
   `Langlands.mem_closure_range_of_inner_annihilators`, which describes the closure of a
   linear image as its double orthogonal complement, places the translate in the closure.
2. `cuspidalHilbertOrbitCoefficient` (module
   `Langlands.Automorphic.CuspidalHilbertOrbitCoefficientProof`) proves
   `CuspidalHilbertOrbitCoefficientStatement.{u}` with no hypotheses. That statement says:
   for every such `T` with unitary central character and every band `L²` vector `w`, the
   orbit integrands are integrable, and there is a linear coefficient map from the original
   vectors to the smooth functions on the archimedean group. Its values are the actual
   coefficient integrals, it intertwines the enveloping actions, and its values are jointly
   finite.

Both theorems are stated at the same universe `u`, so the term proves the target at every
universe level of the statement. Its axioms are `propext`, `Classical.choice` and
`Quot.sound`.

## Declarations

- `cuspidalBandOrbitClosure : CuspidalBandOrbitClosureStatement.{u}` (theorem).

## Provenance

The statement is an internal step of the Library's treatment of cuspidal operator
realizations. It records that the archimedean orbit of an original vector stays in the
Hilbert closure of the original band image. This module only composes the reduction in
`Langlands.Automorphic.CuspidalBandOrbitClosure` with the coefficient theorem in
`Langlands.Automorphic.CuspidalHilbertOrbitCoefficientProof`. The mathematical sources of
those steps are described in their own Markdown pages.

The conclusion concerns translates of original vectors only. This module does not construct
a group action on the whole source completion.
