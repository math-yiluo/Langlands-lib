# The monodromy and functorial properties of the canonical extension

Module `Langlands.Correspondence.Laumon.CanonicalExtensionProof`. The theorem
`Langlands.Henniart.Laumon.canonicalExtensionMonodromy` proves
`Langlands.Henniart.Laumon.CanonicalExtensionMonodromyStatement`, which is stated in
`Langlands.Correspondence.Laumon.CanonicalExtension`.

The statement collects the properties of the Katz–Gabber canonical extension of Laumon 1987,
Théorème (2.2.2.2) and the paragraph after it, p. 157, and Katz 1986, Theorem (1.5.6) and
Corollary (1.5.7), pp. 85–86. Let `k` be a finite field, `ℓ` a prime different from the
characteristic of `k`, `e` an end and `r` a Katz–Gabber retraction at `e`
(`IsKatzGabberRetraction k e r`). For continuous finite-dimensional `ℓ`-adic representations `V`
of the Galois group of the end field, the canonical extension of `V` along `r` has local
monodromy at `e` isomorphic to `V`, is tame at the opposite end and is special; every special
lisse sheaf on `𝔾_m` with local monodromy at `e` isomorphic to `V` is isomorphic to it; its
geometric monodromy is finite when the inertia group acts on `V` through a finite quotient. The
construction is functorial (`canonicalExtensionMap` is the unique morphism with the given stalk
map), exact, and compatible with tensor products, with pullback of lisse sheaves on `Spec k`
along the structure map of `𝔾_m`, and with finite extension of the ground field.

## Proof

The proof is a composition of results of the Library; it adds no new argument.

1. Katz's special-cover equivalence, `SpecialCoverEquivalenceStatement` (Katz 1986, Main Theorem
   (1.4.1), p. 76, in the henselian form of Laumon 1987, (2.2.2), p. 156), is obtained from
   `specialCoverEquivalence_of_cofinality_of_galoisLift`
   (module `Langlands.Correspondence.Laumon.SpecialCoverEquivalenceReduction`), applied to
   - `geometricTameKummerCofinality : GeometricTameKummerCofinalityStatement`
     (module `Langlands.Correspondence.Laumon.GeometricTameKummerCofinalityProof`): over an
     algebraically closed field, the Kummer covers of `𝔾_m` of degree prime to the
     characteristic are connected and tame at `0` and at `∞`, and every connected finite étale
     cover of `𝔾_m` tame at `0` and at `∞` is isomorphic to one of them;
   - `laurentKummerGaloisLift : LaurentKummerGaloisLiftStatement`
     (module `Langlands.Correspondence.Laumon.LaurentKummerGaloisLiftProof`): let `k'` be a
     finite separable extension of `k`, `n ≥ 1` an integer not zero in `k'`, and `ψ` a
     homomorphism from the algebraic closure of `endGenericClosure k` to the algebraic closure
     of `k'((u))` extending `endKummerMap k k' n` (constants to constants, `t ↦ u ^ n`). An
     automorphism `τ` of the algebraic closure of `endGenericClosure k` over the end field
     that **fixes every element sent by `ψ` to a constant of `k'` and every element sent by
     `ψ` to `u`** is induced through `ψ` by an automorphism of the algebraic closure of
     `k'((u))` over `k'((u))`, that is `α (ψ x) = ψ (τ x)` for all `x`. The fixing conditions
     are needed: an automorphism moving a chosen `n`-th root of `t` does not lift in this way.
2. The Katz–Gabber retraction theorem, `KatzGabberRetractionStatement` (Katz 1986,
   (1.4.7)–(1.4.11), pp. 81–83; Laumon 1987, Théorème (2.2.2.2), p. 157), follows from step 1 by
   `katzGabberRetractionStatement_of_specialCoverEquivalence`
   (module `Langlands.Correspondence.Laumon.KatzGabberRetraction`).
3. The preservation of speciality under finite extension of the ground field,
   `GmBaseChangeSpecialStatement` (Katz 1986, Lemma 1.3.2, (1) ⇒ (3), pp. 74–75), is
   `gmBaseChangeSpecial` (module `Langlands.Correspondence.Laumon.GmBaseChangeSpecial`).
4. `canonicalExtensionMonodromy_of_retraction`
   (module `Langlands.Correspondence.Laumon.CanonicalExtensionReduction`) proves that the
   statements of steps 2 and 3 imply `CanonicalExtensionMonodromyStatement`; applying it to the
   proofs of steps 2 and 3 gives the theorem.

The theorem depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
