# The local Fourier functor on simple lisse sheaves of the completed end

Fix a finite field `k` and a prime `ℓ`. All punctured Fourier ends are
`Spec (endField k)`, and `X = LaurentSeries k` is the completion of the
henselian end field. Let

`e : LocalFourierEndLisse k ℓ .zero ≌ LocalFourierSlopeLisse k ℓ`

be an equivalence from the arithmetic `ℓ`-adic lisse sheaves at the origin
onto the full subcategory of those at the dual infinity all of whose slopes
are `< 1`, which preserves and reflects irreducibility of the arithmetic
monodromy (`PreservesIrreducibleMonodromy`). This is the shape of the
equivalence in `LocalFourierEquivalenceStatement` (module
`LocalFourierInverse`; Laumon (2.4.3)(i) c)). This module turns `e` into an
endofunctor of the simple lisse sheaves on `Spec X` and proves four of the
five properties collected in `HasLocalFourierClassLaws` (module
`LadicFourierLisseFunctor`): full, faithful, the rank and Swan formula, and
the essential image. It does not treat the twist property.

## Declarations

- `slopeSupport_of_equiv`: equivalent representations have the same slope
  support, since an equivalence carries each slope summand onto the slope
  summand (`slopeSummand_map_equiv`).
- `IsLocalFourierStalkIdentification.equiv`: two representations identified
  with the same local Fourier stalk, by identifications intertwining the same
  action maps, are equivalent; the equivalence is `θ' ⁻¹ ∘ θ`.
- `simple_iff_isIrreducible_endField`: a lisse sheaf on the end field is
  simple if and only if its monodromy is irreducible
  (`simple_iff_isIrreducible_fieldMonodromy`).
- `PreservesIrreducibleMonodromy`: the irreducibility clause of
  `LocalFourierEquivalenceStatement`, as a predicate on `e`.
  `simple_equivalence_functor_obj_iff` turns it into "preserves and reflects
  simplicity".
- `localFourierHenselianSimpleFunctor`: the restriction of
  `e.functor` followed by the inclusion of the slope `< 1` subcategory to the
  simple lisse sheaves on `Spec (endField k)`, an endofunctor of
  `SimpleFieldLisseSheaves ℓ (endField k)`. It is full and faithful, since
  `e.functor` is an equivalence and the inclusions of full subcategories are
  fully faithful.
- `localFourierCompletedSimpleFunctor`: its conjugate by the completion
  equivalence `endCompletionSimpleEquivalence` (module
  `CompletionLisseEquivalence`), an endofunctor of
  `SimpleFieldLisseSheaves ℓ X`; full and faithful as a composite of fully
  faithful functors.
- `completedSimpleMonodromyEquiv` and `localFourierCompletedMonodromyEquiv`:
  the monodromy of a simple sheaf `G` on `X`, and of its image, is the
  restriction along `completionRestriction k` of the monodromy of its
  henselian preimage, and of `e` applied to that preimage. They combine the
  counit of the completion equivalence with `endCompletionMonodromyEquiv`.
- `rank_restrict_completionRestriction`: restriction along
  `completionRestriction k` does not change the rank.
- `localFourierCompletedSimpleFunctor_essImage` (image): every simple `G` on
  `X` all of whose slopes are `< 1` is isomorphic to the image of a simple
  sheaf. The henselian preimage `H` of `G` has the same slopes, computed on
  the completed trait (`slopeSupport_of_equiv`), so it lies in
  `LocalFourierSlopeLisse`; `e.inverse` applied to it is simple by the
  irreducibility clause, and the counits of `e` and of the completion
  equivalence give the isomorphism.
- `localFourierCompletedSimpleFunctor_rank_swan` (rank and Swan): for a
  prime `ℓ` different from the characteristic of `k`
  (`[Fact (ringChar k ≠ ℓ)]`), if `e` lifts `F^(0,∞')` for a nontrivial `ψ`
  and a compatible system `S` (`IsLocalFourierLisseLift`), the rank and Swan
  statement
  `LocalFourierZeroInfinityRankSwanStatement` (module `LocalFourierRankSwan`),
  taken as a hypothesis, gives rank `r + s` and Swan conductor `s` for the
  image of a simple sheaf of rank `r` and Swan conductor `s`. The
  representation `W` of that statement and the monodromy of `e(H)` are
  identified with the same Fourier stalk, so they are equivalent
  (`IsLocalFourierStalkIdentification.equiv`); restriction along
  `completionRestriction k` and `localFourierCompletedMonodromyEquiv` carry
  this to `X`, and rank and `ladicSwan` are invariant under equivalence
  (`rank_eq_of_equiv`, `ladicSwan_eq_of_equiv`).

## Source

Laumon (1987), `laumon-1987-fourier-weil`, Théorème (2.4.3)(i) b)–c),
printed p. 163, under the standing convention (0.1), printed p. 134, that
`ℓ` is a prime different from the characteristic `p` of `k`: `F^(0,∞')` is an
equivalence onto the representations with
all slopes `< 1`, with `r(F(V)) = r(V) + s(V)` and `s(F(V)) = s(V)`; Henniart
(1988), `henniart-1988-numerical`, §4.3, printed p. 510, uses it in this form
on the `ℓ`-adic representations, `ℓ ≠ p` (§4.1, printed pp. 509–510), of the
Galois group of a local field of characteristic `p`. The transport from the
henselian end to its completion is the derived step of this module. The
construction of the functor, its full faithfulness and the image law use only
the equivalence `e` and hold for any prime `ℓ`.

The equivariant identification of two models of the same stalk is `IsLocalFourierStalkIdentification.equiv`. [Properties of lisse lifts](LocalFourierLisseLiftProperties.md)
