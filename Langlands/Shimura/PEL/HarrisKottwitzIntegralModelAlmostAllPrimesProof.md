# Integral Harris moduli schemes at almost all primes

This module proves the Library statement
`Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.IntegralModelAlmostAllPrimesStatement`
(`Langlands/Shimura/PEL/HarrisKottwitzIntegralModelStatements.lean`) as the theorem

- `integralModelAlmostAllPrimes D C P h compatibility : IntegralModelAlmostAllPrimesStatement D C P h compatibility`,

with the binders of the statement. The statement concerns the integral models of
Kottwitz [*Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc.
5 (1992), §5] for the Harris unitary data. Fix a small rational level \(U_0\). Then
for all primes \(p\) outside a finite set, at every sufficiently small tame level the
integral Harris moduli functor at \(p\) is represented by a scheme that is smooth
over \(\mathcal O_K\otimes\mathbb Z_{(p)}\), the level maps between such schemes
are finite étale, and in the division case the schemes are proper. The spreading-out
argument behind this [EGA IV 8.10.5, 17.7.8] is carried out by results already in
the Library. The proof here combines them.

## Proof

The Library's `integralModelAlmostAllPrimes_of_globalModel`
(`Langlands/Shimura/PEL/HarrisKottwitzIntegralModelAssembly.lean`) derives the
statement from three hypotheses. Each is now a Library theorem:

1. *Existence and finiteness at every prime*: for every prime \(p\), every
   prime-local datum and every comparison `hAway`,
   `IntegralRepresentabilityExistenceStatement Dat P hAway compatibility`. This is
   `integralRepresentabilityExistence`
   (`Langlands/Shimura/PEL/HarrisKottwitzIntegralRepresentabilityExistenceProof.lean`).
2. *A model over \(S\)-integers*: `IntegralGlobalModelStatement D C P h compatibility`.
   This is `integralGlobalModel`
   (`Langlands/Shimura/PEL/HarrisKottwitzIntegralUniformModuli.lean`), the global moduli
   scheme over the \(T_0\)-integers of \(K\) whose base change to
   \(\mathcal O_K\otimes\mathbb Z_{(p)}\) represents the integral Harris moduli
   functor at a sufficiently small principal tame level, for every prime \(p\) not
   below \(T_0\).
3. *Proper generic fibres in the division case*:
   `IntegralGenericProperStatement D C P h compatibility`. It is obtained from
   `integralGenericProper_of_discreteValuativeExistence`
   (`Langlands/Shimura/PEL/HarrisKottwitzIntegralGenericProper.lean`) applied to the
   existence hypothesis of item 1 and to
   `HarrisTaylorCMWeilLevel.divisionCMDiscreteValuativeExistence`
   (`Langlands/Shimura/PEL/HarrisTaylorCMDivisionValuativeExistenceProof.lean`), the
   extension of normalized Harris classes over discrete valuation rings in the
   division case. Its prerequisite arguments are the fields of `P` together with the
   Library theorems `dualAbelianBaseChangeNaturality` and `torsionFiniteEtale`,
   which Lean fills in by unification with the hypothesis of
   `integralGenericProper_of_discreteValuativeExistence`.

The last theorem needs the instance `IsCMField K`, which the proof supplies as
`IsCMField.ofCMExtension E K` (\(K\) is a totally imaginary quadratic extension of
the totally real field \(E\)).
