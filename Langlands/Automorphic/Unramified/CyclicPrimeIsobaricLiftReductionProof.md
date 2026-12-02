# Proof of Arthur–Clozel III.4.2(a) from the joint rank induction

`Langlands.Automorphic.Unramified.cyclicPrimeIsobaricLiftReduction` proves
`CyclicPrimeIsobaricLiftReductionStatement.{uF, uE, uV, uW}` at four
independent universe levels. Its premises are
`CyclicPrimeJointRankInductionStatement.{uF, uE, uV, uW}` and
`CuspidalEulerConstituentRecoveryStatement.{uE, uW}`. Its conclusion is
`CyclicPrimeIsobaricLiftStatement.{uF, uE, uV, uW}`, Arthur–Clozel
Theorem III.4.2(a) for the Library's isobaric data. The number fields may
have real places.

## The proof

Fix number fields `F` and `E` with `E/F` Galois of prime degree and compact
adele quotients, a Hecke character `η` of `F` with `η.HasNormKernel E`, and an
actual cuspidal realization `S` of rank `r + 1` over `F` with unitary central
character whose class is not fixed by the determinant twist by `η`.

1. The Galois group `E ≃ₐ[F] E` has prime order
   (`IsGalois.card_aut_eq_finrank`), so it is cyclic
   (`isCyclic_of_prime_card`); choose a generator `σ`
   (`IsCyclic.exists_generator`).
2. The joint rank induction at `F`, `E`, `σ`, `η` and the positive rank
   `r + 1` gives the going-up clause `CyclicPrimeGoingUpAtRank` at that rank.
   Its first part, applied to `S`, its unitary central character and the
   failure of the self-twist, supplies an actual cuspidal realization `T` of
   rank `r + 1` over `E` with unitary central character whose class is a weak
   base change of the class of `S` (`IsoClass.IsWeakBaseChangeOf`). The
   `σ`-stability of `T` that the clause also supplies is not used.
3. `IsobaricData.isWeakBaseChangeOf_ofCuspidal_iff` turns this relation between
   classes into the relation `IsobaricData.IsWeakBaseChangeOf` between the
   singleton data of the two classes.
4. The witness is the class `d` of `T`. Its singleton datum is unitary:
   `CuspidalOperatorRealization.isUnitarizable_of_hasUnitaryCentralCharacter`
   makes `T` unitarizable, and `IsobaricData.isUnitary_ofCuspidal` turns this
   into unitarity of the singleton datum.
5. For a unitary datum `D` over `E`: if `D` is a weak base change of the
   singleton datum of `S`, then
   `IsobaricData.IsWeakBaseChangeOf.unique_of_eulerConstituentRecovery`, from
   the module
   `Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeUniquenessProof`,
   applied with the supplied recovery over `E`, gives `D` equal to the
   singleton datum of `d`. Conversely, the singleton datum of `d` is a weak
   base change by step 3.

The uniqueness in step 5 does not use the unitarity of `D`. The structure of
the argument follows `exists_unitary_weakBaseChange_ofCuspidal_of_jointRankInduction`
and `cyclicPrimeIsobaricBaseChangeReduction` in the module
`Langlands.Automorphic.Unramified.CyclicPrimeIsobaricBaseChangeReductionProof`,
restricted to the case of a cuspidal input that is not a self-twist, where the
lift is a single cuspidal class.

## Source

Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
the Trace Formula* (1989), `arthur-clozel-1989-base-change`, SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
Theorem III.4.2(a), printed p. 202 (PDF p. 216), with uniqueness from (2.4),
printed p. 200 (PDF p. 214). The going-up clause stands for the existence of
the cuspidal lift in (a), and the recovery premise stands for (2.4).
