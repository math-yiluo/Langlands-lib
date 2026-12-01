# Arthur–Clozel III.4.2(a) from the joint rank induction

This statement module defines one proposition,
`Langlands.Automorphic.Unramified.CyclicPrimeIsobaricLiftReductionStatement`,
with four independent universe parameters `uF`, `uE`, `uV` and `uW` for the
lower field, the upper field and the spectral presentations over the two
fields. It states an implication and does not prove it.

## The statement

`CyclicPrimeIsobaricLiftReductionStatement.{uF, uE, uV, uW}` is the
implication

- `CyclicPrimeJointRankInductionStatement.{uF, uE, uV, uW}` (the going-up and
  going-down clauses for Galois extensions of prime degree, at every positive
  rank; module
  `Langlands.Automorphic.Unramified.CyclicPrimeJointRankInductionStatement`),
- `CuspidalEulerConstituentRecoveryStatement.{uE, uW}` (Euler constituent
  recovery over number fields in the universe `uE` of the upper field, with
  presentations in `uW`; module
  `Langlands.Automorphic.Unramified.CuspidalSpectralRigidityStatement`),
- imply `CyclicPrimeIsobaricLiftStatement.{uF, uE, uV, uW}` (module
  `Langlands.Automorphic.Unramified.IsobaricCyclicTransferStatement`).

The conclusion is the Library's form of Arthur–Clozel, Theorem III.4.2(a).
Let `F` and `E` be number fields with `E/F` Galois of prime degree, with
compact adele quotients, and let `η` be a Hecke character of `F` with
`η.HasNormKernel E`. Let `S` be an actual cuspidal realization of rank `r + 1`
over `F` with unitary central character whose class is not fixed by the
determinant twist by `η`. Then some cuspidal class `d` of rank `r + 1` over
`E`, with unitary singleton datum, is the only unitary isobaric datum over `E`
that is a weak base change of the singleton datum of `S`.

The number fields may have real places. Neither premise carries a totally
complex hypothesis, and the conclusion has none.

## Universe levels

The joint rank induction and the conclusion are taken at the same four
levels: the fields `F : Type uF` and `E : Type uE`, the presentations over `F`
in `uV` and those over `E` in `uW`, as in
`IsobaricData.IsWeakBaseChangeOf.{uF, uE, uV, uW}`. The recovery premise is
needed only over the upper field: uniqueness of a weak base change compares
spectral systems attached to isobaric data over `E`, and
`IsobaricData.IsWeakBaseChangeOf.{uF, uE, uV, uW}` attaches those through
presentations in `uW`. Hence the premise is
`CuspidalEulerConstituentRecoveryStatement.{uE, uW}`, its field universe
instantiated at `uE` and its presentation universe at `uW`. The neighbouring
`CyclicPrimeIsobaricBaseChangeReductionStatement` uses the same levels.

## Relation to the neighbouring reduction

`CyclicPrimeIsobaricBaseChangeReductionStatement`, in the module
`Langlands.Automorphic.Unramified.CyclicPrimeIsobaricBaseChangeReductionStatement`,
has the same two premises and concludes Theorem III.4.2(c), existence and
uniqueness of the unitary weak base change of every unitary isobaric datum.
The present statement asks for the finer information of part (a): when the
cuspidal input is not a determinant self-twist by `η`, its unique weak base
change is a single cuspidal class. Part (c) alone does not give this, since it
does not say how many constituents the lift has.

## Mathematical route

The going-up clause at rank `r + 1` of the joint rank induction, for a
generator `σ` of the cyclic Galois group, gives in the case `π ≇ π ⊗ η` an
actual cusp over `E` with unitary central character whose class is a weak base
change of the class of `S`. Its singleton datum is unitary, and Euler
constituent recovery over `E` makes every weak base change of the singleton
datum of `S` equal to it.

## Source

Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced Theory of
the Trace Formula* (1989), `arthur-clozel-1989-base-change`, SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
Theorem III.4.2(a), printed p. 202 (PDF p. 216), where all representations are
induced from cuspidal and `E/F` is cyclic of prime degree: if `π` is cuspidal
and `π ≇ π ⊗ η`, there is a unique `σ`-stable representation `Π` of
`G(𝔸_E)` lifting `π`, and `Π` is cuspidal. Uniqueness among representations
induced from cuspidal rests on (2.4), printed p. 200 (PDF p. 214): if two
cuspidal data on Levi subgroups of `GL(n)` have the same Hecke matrices at
almost all places, they are conjugate. Arthur and Clozel cite it from
Jacquet–Shalika, *On Euler products and the classification of automorphic
forms II* (1981), Theorem 4.4; `CuspidalEulerConstituentRecoveryStatement` is
the numerical recovery step of that theorem. Here the going-up clause of
`CyclicPrimeJointRankInductionStatement` stands for the existence part of (a),
and the recovery premise stands for (2.4). The implication is a derived
formulation of these steps for the Library's isobaric data and attached
spectral presentations; it is not a separately printed theorem.
