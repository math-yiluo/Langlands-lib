# Ground base change of the prime-adic Weil pairing

Let \(b\colon S'\to S\) be a morphism of schemes, \(A\) an abelian scheme over
\(S\), \(A'=(\mathrm{baseChange}\ b)(A)\) its pullback, \(T\) a scheme over
\(S'\) and \(p\) a prime. Viewing \(T\) over \(S\) through \(b\) does not
change the scheme \(T\), so the prime-adic Tate modules of \(A'\) at \(T\) and
of \(A\) at \(T\) over \(S\) are canonically isomorphic. The Library's
`Tate.PrimeAdic.integralBaseChange` and `Tate.PrimeAdic.rationalBaseChange`
(module `PrimeBaseChange`) give these isomorphisms. This module proves that
the prime-adic Weil pairing is compatible with them. It is the prime-adic
counterpart of `integralWeilValue_baseChange` and
`rationalWeilBilinearMap_baseChange` (module `WeilBaseChange`) and of
`rationalWeilAlongHomBilinearMap_baseChange` (module
`WeilAlongHomBaseChange`), which treat Tate modules indexed by a set of
orders.

## Data

The dual of \(A\) is the dual commutative group scheme built by
`dualCommGroupSchemeFromEvaluation` from a dual scheme `hA`, a line bundle
`MA` and an evaluation isomorphism `evaluationA`. The dual of \(A'\) is built
in the same way from separately supplied data `hA'`, `MA'`,
`evaluationA'`. Both constructions also take the pullback and tensor
coherence statements and the Picard-zero stability statement. The comparison
of the two duals uses in addition the universality statement
`PicardZeroUniversalBaseChangeStatement`, through the Library's
`dualLevelBaseChange`. For the dual abelian schemes and dual-valued
homomorphisms the geometry data `geometryA` and `geometryA'` are also
fixed. The pairing theorems assume that \(S\) and \(S'\) are quasi-separated
and take the finite Weil transition compatibility `compatibility`.

## The dual comparison

`dualPrimeIntegralBaseChange` is the \(\mathbb Z_p\)-linear equivalence from
the integral prime-adic Tate module of the dual of \(A'\) at \(T\) to that of
the dual of \(A\) at \(T\) over \(S\). On the coordinate at level \(p^n\) it is
`dualLevelBaseChange` at order \(p^n\). This is compatible with the
transition maps by `dualLevelBaseChange_transition`, and with
\(\mathbb Z_p\)-scalars because those act on level \(p^n\) through
\(\mathbb Z/p^n\). `evaluation_dualPrimeIntegralBaseChange` records the
coordinate formula. `dualPrimeRationalBaseChange` is its extension of scalars
to \(\mathbb Q_p\), with the pure-tensor formula
`dualPrimeRationalBaseChange_tmul`.

Let \(\lambda\colon A\to A^\vee\) be a homomorphism to the dual abelian
scheme and \(\lambda'\colon A'\to A'^\vee\) its canonical base change
`canonicalDualValuedBaseChange`. `dualPrimeIntegralBaseChange_canonicalDualValuedBaseChange`
proves that the dual comparison carries the prime-adic Tate map of
\(\lambda'\) to that of \(\lambda\) after the comparison for \(A\). At each
level this is the Library's `dualLevelBaseChange_canonicalDualValuedBaseChange`
at order \(p^n\).
`dualPrimeRationalBaseChange_canonicalDualValuedBaseChange` is the rational
form, by induction on tensors.

## The pairing

- `primeWeilValue_baseChange`: for \(x\) in the integral prime-adic Tate
  module of \(A'\) at \(T\) and \(y\) in that of its dual,
  \(e_{A'}(x,y)=e_A(\beta x,\beta^\vee y)\). Here \(\beta\) is
  `integralBaseChange`, \(\beta^\vee\) is `dualPrimeIntegralBaseChange`, and
  both values lie in the same integral twist of \(\Gamma(T,\mathcal O_T)\).
  At level \(p^n\) this is the Library's finite Weil base change
  `finiteWeilLevelBilinearMap_baseChange`.
- `primeRationalWeilBilinearMap_baseChange` is the rational statement with
  `rationalBaseChange` and `dualPrimeRationalBaseChange`. It is proved on pure
  tensors, where both sides are \((qr)\otimes\) the integral values.
- `primeRationalWeilAlongHomBilinearMap_baseChange` concerns the pairing
  \((x,y)\mapsto e(x,\lambda y)\). The value for \(A'\) and \(\lambda'\) at
  \((x,y)\) equals the value for \(A\) and \(\lambda\) at
  \((\beta x,\beta y)\), where \(\beta\) is now `rationalBaseChange`.
- `primeRationalWeilAlongHom0BilinearMap_baseChange_ofHom` is the same
  identity for `primeRationalWeilAlongHom0BilinearMap` at the rationalized
  homomorphisms `Rationalization.ofHom λ'` and `Rationalization.ofHom λ`.

## Provenance and scope

This is derived infrastructure built from the Library modules
`FiniteWeilBaseChange`, `WeilBaseChange`, `WeilAlongHomBaseChange`,
`PrimeBaseChange`, `WeilPrime`, `WeilRationalPrime`,
`WeilRationalPrimeAlongHom` and `WeilPrimeAwaySplit`. Edixhoven, van der
Geer and Moonen, *Abelian Varieties*, preliminary draft built 2012-02-08,
Chapter VII, Proposition (7.4) and Theorem (7.5), printed pp. 99–100, provide
the base-change-compatible character construction behind the finite theorem
`finiteWeilLevelBilinearMap_baseChange`. Chapter XI, Definition (11.11),
printed p. 162, fixes the normalization of the finite pairing and the
pullback in the second variable. The prime-adic limit and the rational
statements here are deduced coordinate by coordinate from the Library's
finite statements; they are not new geometric results from that source.
