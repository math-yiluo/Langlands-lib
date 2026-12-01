# The unrestricted singleton branch with multiplicity from the totally complex one

Module `Langlands.Global.Arithmetic.HarrisProposition48MultiplicitySingletonBranchOfTCProof`.

## Theorem

`proposition48MultiplicitySingletonBranchOfTC :
Proposition48MultiplicitySingletonBranchOfTCStatement.{uF, uV}` proves the statement of
`Langlands/Global/Arithmetic/HarrisProposition48MultiplicitySingletonReductionStatement.lean`:

```
Proposition48MultiplicitySingletonBranchTCStatement.{uF, uV} →
  Proposition48MultiplicitySingletonBranchStatement.{uF, uV}
```

Both statements are in
`Langlands/Global/Arithmetic/HarrisProposition48MultiplicityStatement.lean`. They concern
the singleton branch of the induction for Harris (1998), Proposition 4.8, with
Harris's Theorem 1.2 with multiplicity (`Harris1998Theorem12CuspidalMultiplicityStatement`)
among the premises, and have the same body. Of their four premises, Theorem 1.2 with
multiplicity is common, and the other three (spectral rigidity, isobaric invariance and
cyclic stable descent) are the totally complex forms in the first and the unrestricted
forms in the second.

## Proof

Assume the totally complex branch `hTC` and the premises of the unrestricted branch:
Theorem 1.2 with multiplicity, `CuspidalSpectralRigidityStatement.{0, uV}`,
`Proposition48IsobaricInvarianceStatement.{uV}` and
`CyclicStableDescentStatement.{0, 0, uV, uV}`. Apply `hTC` to

1. the same Theorem 1.2 with multiplicity;
2. the theorem `cuspidalSpectralRigidityTC`
   (`Langlands/Automorphic/Unramified/CuspidalSpectralRigidityTCProof.lean`), which proves
   `CuspidalSpectralRigidityTCStatement.{0, uV}`;
3. the theorem `proposition48IsobaricInvarianceTC`
   (`Langlands/Global/Arithmetic/HarrisProposition48IsobaricInvarianceTCProof.lean`),
   which proves `Proposition48IsobaricInvarianceTCStatement.{uV}`;
4. the totally complex cyclic stable descent `CyclicStableDescentTCStatement.{0, 0, uV, uV}`,
   obtained from the unrestricted one by applying it to the same fields and data and
   forgetting the instance `[NumberField.IsTotallyComplex F]` (the two statements have the
   same body otherwise).

The result is the body of the unrestricted target. The unrestricted spectral rigidity and
isobaric invariance premises are not used.

## Sources

- M. Harris, *The local Langlands conjecture for GL(n) over a p-adic field, n < p*,
  Invent. Math. 134 (1998), Proposition 4.8 and its proof (printed pp. 201–203).
- G. Henniart, *Sur la conjecture de Langlands locale pour GL_n*, J. Théor. Nombres
  Bordeaux 13 (2001), §5.5 (Theorem 1.2 with multiplicity) and §§5.8–5.12.
