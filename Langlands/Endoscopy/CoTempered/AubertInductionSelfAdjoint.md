# Duality of induction from a self-adjoint duality functor

Module: `Langlands.Endoscopy.CoTempered.AubertInductionSelfAdjoint`.

This module holds the category theory behind one proof of AGIKMS Theorem B.2.3(5)
(Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, Appendix B, p. 159). The theorem says
that the Aubert functor turns parabolic induction from `P` into parabolic induction from
the opposite parabolic `P̄`. The companion module `AubertInductionAdjoint` derives such
isomorphisms from involutivity `D ⋙ D ≅ 𝟭` of the duality functors (Theorem B.2.3(4)).
Here the inputs are different: a self-adjointness of `X ↦ D(X)∨`, and the commutation of
both inductions with the smooth contragredient. AGIKMS cite (5) from Bernstein's notes
(Theorem 31(4)); the route through right adjoints below is the one formalized here.

## Declarations

All declarations are in the namespace `Langlands.Endoscopy.CoTempered`, for categories
`C` and `M`.

- `antiEquivalenceOfBidual V η : C ≌ Cᵒᵖ`, for `V : Cᵒᵖ ⥤ C` and a natural isomorphism
  `η : 𝟭 C ≅ V.rightOp ⋙ V`. Its functor is `V.rightOp` and its inverse is `V`, by `rfl`
  (`antiEquivalenceOfBidual_functor`, `antiEquivalenceOfBidual_inverse`). It is built
  with `CategoryTheory.Equivalence.mk`. The counit is `η` read in `Cᵒᵖ`, and the unit is
  `η` adjusted for the triangle identities.
- `adjunctionOfSelfAdjoint V η D s : D ⊣ V.rightOp ⋙ D.op ⋙ V`, for an endofunctor `D`
  and `s : (D.op ⋙ V).rightOp ⊣ D.op ⋙ V`. So `X ↦ V(D(V X))` is a right adjoint of `D`.
  Proof: compose `s` with the adjunction `V ⊣ V.rightOp` of the anti-equivalence. The
  left adjoint `(D.op ⋙ V).rightOp ⋙ V` is identified with `D` through `η`
  (`Adjunction.ofNatIsoLeft`).
- `inductionIsoOfRightAdjoints aG aM adj adj' J : I ⋙ EG ≅ EM ⋙ I'`, for adjunctions
  `aG : DG ⊣ EG`, `aM : DM ⊣ EM`, `adj : R ⊣ I`, `adj' : R' ⊣ I'` and an isomorphism
  `J : DG ⋙ R ≅ R' ⋙ DM`. Both sides are right adjoints of `DG ⋙ R`
  (`Adjunction.comp`, `Adjunction.ofNatIsoLeft`, `Adjunction.rightAdjointUniq`).
- `isoOfEquivalenceCompIso e h : F ≅ G` from `h : e.functor ⋙ F ≅ e.functor ⋙ G`, for an
  equivalence `e`. It whiskers `h` by `e.inverse` and uses the counit.
- `inductionIsoOfSelfAdjoint VC VM ηC ηM sG sM adj adj' J dI dI' : I ⋙ DG ≅ DM ⋙ I'`.
  The hypotheses: anti-equivalences `VC`, `VM` with bidual isomorphisms `ηC`, `ηM`;
  self-adjunctions `sG : (DG.op ⋙ VC).rightOp ⊣ DG.op ⋙ VC` and `sM` (the same for `DM`);
  `adj : R ⊣ I` and `adj' : R' ⊣ I'`; `J : DG ⋙ R ≅ R' ⋙ DM`; and the commutation of
  both right adjoints with the dualities, `dI : I.op ⋙ VC ≅ VM ⋙ I` and
  `dI' : I'.op ⋙ VC ≅ VM ⋙ I'`.
- `inductionIsoOfSelfAdjointOn`: the same on full subcategories `PC` of `C` and `PM` of
  `M` that `DG`, `DM`, `R`, `R'`, `I`, `I'` preserve. The adjunctions are given on `C`
  and `M`, and `J` on `PC.ι`. The dualities, their bidual isomorphisms and the
  self-adjunctions are given on the full subcategories, with `DG` and `DM` lifted by
  `ObjectProperty.lift`. The commutation isomorphisms are given after composing with
  the inclusion: `Il.op ⋙ VC ⋙ PC.ι ≅ VM ⋙ PM.ι ⋙ I`, where `Il` is the lift of `I`,
  and likewise for `I'`. The conclusion is `PM.ι ⋙ I ⋙ DG ≅ PM.ι ⋙ DM ⋙ I'`.

## Proof of `inductionIsoOfSelfAdjoint`

Write `EG := VC.rightOp ⋙ DG.op ⋙ VC` and `EM := VM.rightOp ⋙ DM.op ⋙ VM`, the right
adjoints from `adjunctionOfSelfAdjoint`. `inductionIsoOfRightAdjoints` gives
`K : I ⋙ EG ≅ EM ⋙ I'`. Then `dI` gives `I ⋙ VC.rightOp ≅ VM.rightOp ⋙ I.op` (taking
`NatTrans.rightOp` of its components), and `dI'` replaces `VM ⋙ I'` by `I'.op ⋙ VC`.
Together they turn `K` into

`VM.rightOp ⋙ (I ⋙ DG).op ⋙ VC ≅ VM.rightOp ⋙ (DM ⋙ I').op ⋙ VC`.

`VM.rightOp` is the functor of an equivalence, so `isoOfEquivalenceCompIso` removes it.
`VC` is the inverse of an equivalence, hence fully faithful, so whiskering by it reflects
isomorphisms. That gives `(I ⋙ DG).op ≅ (DM ⋙ I').op`, and `NatIso.removeOp` gives the
result.

The `On` version restricts the adjunctions to the full subcategories with
`Adjunction.restrictFullyFaithful`. It lifts `J`, `dI`, `dI'` with `isoOfCompιIso` (from
`AubertInductionAdjoint`), applies `inductionIsoOfSelfAdjoint`, and whiskers the result
by `PC.ι`.
