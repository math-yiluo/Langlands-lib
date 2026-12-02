# Transfer of the Frobenius sequence along a lifted adjunction

Module `Langlands.CategoryTheory.IsoAlgebraFrobeniusSequenceLift`, namespace
`Langlands.IsoAlgebra`. It builds on `Langlands.CategoryTheory.IsoAlgebraFrobeniusSequenceTransfer`
(`frobeniusSequence_map_of_iso`, `frobAut`) and on the transport of algebras with invertible
structure morphism of weil-conjectures (`Endofunctor.IsoAlgebra.mapOfNatIso`,
`mapOfNatIsoAdjunction`, `mateIso`).

## Notation

An object of `IsoAlgebra F` is a pair \((M, \varphi : F M \cong M)\). For `e : L ⋙ G ≅ F ⋙ L`,
`mapOfNatIso e` sends \((M, \varphi)\) to \((L M, e_M ; L\varphi)\). Composition is written in
diagram order, as in Lean. `mapOfNatIso_obj_str_hom` and `ofCompIso_obj_str_hom` record the
structure morphisms of `mapOfNatIso e` and `ofCompIso e`.

## Lifts of adjunctions to automorphisms

- `idExchange F : F ⋙ 𝟭 ≅ 𝟭 ⋙ F`, made of the unitors. For an adjunction `adj : F ⊣ G`,
  `liftId F = mapOfNatIso (idExchange F)` and
  `liftIdRight adj = mapOfNatIso (mateIso adj (idExchange F))` apply \(F\) and \(G\) to pairs
  \((M, \alpha)\) of an object and an automorphism. `liftIdAdjunction adj` is the lifted
  adjunction.
  - `mateIso_idExchange_hom_app`: the mate of the unitors is the identity. This is the triangle
    identity \(\eta_{G M} ; G(\varepsilon_M) = 1\).
  - `aut_liftIdRight_obj`: the automorphism of `liftIdRight adj K` is \(G\) applied to that of
    \(K\).
- For `e : L ⋙ T ≅ L` and `adj : L ⊣ R` with \(T\) an equivalence:
  - `exchLift e = mapOfNatIso (exchangeIso e)` and
    `exchLiftRight e adj = mapOfNatIso (mateIso adj (exchangeIso e))`, with adjunction
    `exchLiftAdjunction e adj`.
  - `ofCompIsoRightAdjoint e adj` is `exchLiftRight e adj` followed by the invariants, and
    `transportAut e adj K` is the automorphism of `exchLiftRight e adj K`.
  - `transportAut_eq`: `transportAut e adj K` is `(mateIso adj (exchangeIso e)).hom.app M`
    followed by \(R(\varphi)\), for \(K = (M, \varphi)\). So it depends only on \(M\) and
    \(\varphi\).

## The setting of the transfer

Section `Lift` fixes:

- two data `adj : L ⊣ R`, `e : L ⋙ T ≅ L` (categories \(C, D\)) and `adj' : L' ⊣ R'`,
  `e' : L' ⋙ T' ≅ L'` (categories \(C', D'\)), with \(T, T'\) equivalences;
- adjunctions `adjI : I ⊣ Iₛ` with \(I : C \to C'\), and `adjJ : J ⊣ Jₛ` with \(J : D \to D'\);
- exchange isomorphisms `γ : Jₛ ⋙ T ≅ T' ⋙ Jₛ` and `γ' : J ⋙ T' ≅ T ⋙ J`. The mate of `γ'.inv`
  is `γ.hom` (hypothesis `hγ`), so `weilLiftAdjunction adjJ γ γ' hγ` lifts `J ⊣ Jₛ` to
  `mapOfNatIso γ' ⊣ mapOfNatIso γ`;
- a comparison `ζ : I ⋙ L' ≅ L ⋙ J` with the compatibility `hζ`: for every \(N\) in \(C\), the
  morphism `ζ.hom.app N` intertwines the structure of `ofCompIso e' (I N)` with that of
  `mapOfNatIso γ' (ofCompIso e N)`.

## Results

- `liftComparison hζ : liftId I ⋙ exchLift e' ≅ exchLift e ⋙ mapOfNatIso γ'`. On underlying
  objects it is `ζ`. Its compatibility with the structures at \((M, \alpha)\) combines `hζ` at
  \(M\) with the naturality of `ζ` in \(\alpha\).
- `liftComparisonRight`: the conjugate of `liftComparison hζ` (Mathlib's `conjugateIsoEquiv`)
  along the composite adjunctions
  `(exchLiftAdjunction e adj).comp (weilLiftAdjunction adjJ γ γ' hγ)` and
  `(liftIdAdjunction adjI).comp (exchLiftAdjunction e' adj')`. It is an isomorphism of
  functors to `IsoAlgebra (𝟭 C)`:
  `mapOfNatIso γ ⋙ exchLiftRight e adj ≅ exchLiftRight e' adj' ⋙ liftIdRight adjI`.
- `liftMap`: for \(N\) in \(C'\) and \(c = \) `liftIdRight adjI (trivial N)`, a morphism of
  automorphisms
  `exchLiftRight e adj (exchLift e c) ⟶ liftIdRight adjI (exchLiftRight e' adj' (exchLift e' (trivial N)))`.
  Its underlying morphism goes \(R L I_s N \to I_s R' L' N\). It is the composite of three
  morphisms:
  1. `exchLiftRight e adj` applied to the unit of the lifted `J ⊣ Jₛ`;
  2. `liftComparisonRight`;
  3. the image under `exchLiftRight e' adj'`, followed by `liftIdRight adjI`, of the composite
     of the inverse of `liftComparison hζ` at \(c\), a morphism in `IsoAlgebra T'`, with
     `exchLift e'` applied to the counit of `liftIdAdjunction adjI` at `trivial N` (this counit
     is a morphism of `IsoAlgebra (𝟭 C')`, and `exchLift e'` carries it into `IsoAlgebra T'`).
- `unit_liftMap`: the unit of `exchLiftAdjunction e adj` at \(c\), followed by `liftMap`, is
  `liftIdRight adjI` applied to the unit of `exchLiftAdjunction e' adj'` at `trivial N`.
  *Proof.* Mathlib's `unit_conjugateEquiv` rewrites the unit of the first composite adjunction
  followed by the conjugate as the unit of the second followed by the image of the lifted
  `ζ`. The lifted `ζ` cancels against its inverse, naturality of the unit moves the counit
  across, and the triangle identity of `liftIdAdjunction adjI` at `trivial N` finishes.
- `exchLift_liftIdRight_trivial_str_hom` identifies the structure morphism of `exchLift e c`
  with `e.hom.app (Iₛ.obj N)`, the structure on `ofCompIso e (Iₛ.obj N)`.
  Applying `exchLift_trivial_str_hom` to `e'` identifies the structure of
  `exchLift e' (trivial N)` with `e'.hom.app N`, the structure on `ofCompIso e' N`.
- `frobeniusSequence_map_of_lift`. Take \(C, D, C', D'\) abelian, \(R, R'\) additive, \(D, D'\)
  with injective resolutions, and \(I_s\) additive and exact. Assume `hζ`, and for an object
  \(N\) of \(C'\) assume:
  - the unit of `J ⊣ Jₛ` is invertible at `L (Iₛ N)`;
  - the counit of `I ⊣ Iₛ` is invertible at \(N\);
  - `R'.rightAcyclic (L' N)` implies `R.rightAcyclic (L (Iₛ N))`.

  Then `frobeniusSequence e' adj' N` implies `frobeniusSequence e adj (Iₛ N)`.

  *Proof.* The first two assumptions make `liftMap` an isomorphism, since the forgetful functors
  reflect isomorphisms. Let \(\theta\) be its underlying isomorphism
  \(R L I_s N \cong I_s R' L' N\). Apply `frobeniusSequence_map_of_iso` with \(\Phi = I_s\) and
  \(\theta\):
  - the unit condition is the underlying equation of `unit_liftMap`;
  - the Frobenius condition is the commutation of `liftMap` with the automorphisms
    (`comm_aut`). By `transportAut_eq` and the two structure lemmas, the automorphism of the
    source is `frobAut e adj (Iₛ N)`. By `aut_liftIdRight_obj`, that of the target is
    `Iₛ.map (frobAut e' adj' N)`.

## Use

In the geometric application, `I ⊣ Iₛ` is \(i^* \dashv i_*\) for a closed immersion \(i\), and
`J ⊣ Jₛ` is the same adjunction for its base change \(\bar\imath\) to the geometric fibres.
There `γ` and `γ'` are the Frobenius exchange isomorphisms of \(\bar\imath_*\) and
\(\bar\imath^*\), and `ζ` is the comparison of the pullbacks around the base change square. See
`Langlands.Correspondence.Laumon.CondensedFrobeniusSequenceClosedPushforward`.

## Provenance

Standard 2-categorical calculus of adjunctions: lifting adjunctions to algebras, conjugate
natural transformations (Mathlib's `CategoryTheory.conjugateEquiv`), and triangle identities.
The lifts use weil-conjectures' `Endofunctor.IsoAlgebra.mapOfNatIsoAdjunction` and
`Endofunctor.IsoAlgebra.mateIso`
(`WeilConjectures/CategoryTheory/Endofunctor/IsoAlgebraAdjunction.lean`, commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`).
