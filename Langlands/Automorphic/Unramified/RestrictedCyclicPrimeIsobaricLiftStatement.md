# Cyclic base change of a cusp that is not a self-twist, restricted to inductions of characters supercuspidal at a conjugate pair

`Langlands.Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftStatement`
is a proposition definition. It restricts `CyclicPrimeIsobaricLiftStatement`
(Arthur–Clozel, Theorem III.4.2(a), module `IsobaricCyclicTransferStatement`)
to the cuspidal classes to which the monomial cyclic transfer applies it, and
keeps only the part of the conclusion that this application uses. The
definition is not proved in this module. The module proves that the
unrestricted statement implies it
(`restrictedCyclicPrimeIsobaricLift_of_cyclicPrimeIsobaricLift`).

Its universe parameters, in order, are `uF, uE, uV, uW`: `F` lives in `uF`,
`E` in `uE`, and `uV`, `uW` are the universes of the spectral presentations
over `F` and over `E`, as in `CyclicPrimeIsobaricLiftStatement`.

## The statement

**Fields.** `F` and `E` are number fields, `E` is an `F`-algebra, both are CM
fields (`NumberField.IsCMField`), `E/F` is Galois and `Module.finrank F E` is
prime, so `E/F` is cyclic of prime degree. The additive adele quotients of
`F` and `E` are compact; these instance hypotheses are required by the
vocabulary of cuspidal classes.

**The character.** `η` is a Hecke character of `F` with `η.HasNormKernel E`:
it vanishes exactly on `F^× N(𝔸_E^×)`.

**The place.** `v` is a finite place of `F` with `v ≠ Harris.conjPlace F v`:
it is different from its complex conjugate.

**The class.** `S` is a cuspidal realization over `F` of index `r` (matrix
rank `r + 1`). The hypotheses are:

1. `S` has unitary central character
   (`ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter S`);
2. `S.isoClass` has a supercuspidal component at `v`
   (`IsoClass.HasSupercuspidalComponent`);
3. `S.isoClass` has a supercuspidal component at `Harris.conjPlace F v`;
4. `S.isoClass` is not isomorphic to its twist by `η ∘ det`:
   `¬ IsoClass.IsFiniteOrderDeterminantTwist η S.isoClass S.isoClass`;
5. there are a number field `D` over `F` (in the universe of `F`) and a
   unitary Hecke character `ξ` of `D` such that `S.isoClass` is a weak
   automorphic induction of `ξ`
   (`S.isoClass.IsWeakAutomorphicInductionOf ξ`).

**Conclusion.** There is a cuspidal class `d` over `E` of index `r` such that
the isobaric datum `ofCuspidal d` is unitary and is a weak base change of
`ofCuspidal S.isoClass`
(`IsobaricData.IsWeakBaseChangeOf`, the relation of
`CyclicPrimeIsobaricLiftStatement`).

## Comparison with the unrestricted statement

`CyclicPrimeIsobaricLiftStatement` is stated for every cyclic extension `E/F`
of prime degree of number fields, every `η` with norm kernel `E`, and every
cuspidal `S` with unitary central character satisfying hypothesis 4. Its
conclusion gives a class `d` with `ofCuspidal d` unitary such that a unitary
datum over `E` is a weak base change of `S` exactly when it equals
`ofCuspidal d`.

The restricted statement differs as follows.

- `F` and `E` are CM fields.
- The place `v` and hypotheses 2, 3 and 5 are added.
- Of the conclusion only existence is kept: `ofCuspidal d` is unitary and a
  weak base change of `S`. Uniqueness among unitary data is dropped.

## The implication

`restrictedCyclicPrimeIsobaricLift_of_cyclicPrimeIsobaricLift` proves the
restricted statement from `CyclicPrimeIsobaricLiftStatement` at the same
universe levels. The unrestricted statement, applied to `E/F`, `η` and `S`
with hypotheses 1 and 4, gives `d` with `ofCuspidal d` unitary and the
characterization of the unitary weak base changes; applied to `ofCuspidal d`
itself, the characterization says that it is a weak base change of `S`. The
CM structures, the place `v` and hypotheses 2, 3 and 5 are not used.

## Where the statement is applied, and what is known there

The unrestricted statement is the second premise of
`Langlands.Global.HenniartMonomialCyclicTransferExactStabilizerReductionStatement`
(module `HenniartMonomialCyclicTransferExactStabilizerReductionStatement`).
The restricted statement is the second premise of
`Langlands.Global.HenniartMonomialCyclicTransferRestrictedCyclicReductionStatement`
(module `HenniartMonomialCyclicTransferRestrictedCyclicReductionStatement`),
the same implication with this premise in the place of the unrestricted one.
Its conclusion, `HenniartMonomialCyclicTransferExactStabilizerStatement`,
concerns a prime cyclic step `E/F` inside a Galois extension `L` of `F`, a
Hecke character `ξ` of a field `D ⊆ L` carrying the spaced exact-stabilizer
datum of Proposition 4.8 for `F ⊆ D ⊆ Lg`, and a cuspidal class `π` over `F`
that is a weak automorphic induction of `ξ`.

The argument distinguishes whether the image of `E` in `L` lies in that of
`D`. If it does, the weak base change of `π` is assembled from solutions of
the Mackey child problems over `E` given by Proposition 4.8, and the
statement is not applied. If it does not, the restricted statement is applied
with `F`, `E` the fields of the cyclic step, `η` a character with norm kernel
`E` (such a character exists by `HeckeCharacter.cyclicNormKernelCharacter`),
`v` the auxiliary place `Ps.v` of the datum, `S` a representative of `π`, and
`D`, `ξ` the inducing field and character. The following is known there.

- `F` and `E` are CM fields and `E/F` is Galois of prime degree: hypotheses
  of `HenniartMonomialCyclicTransferExactStabilizerStatement`. So is the
  CM structure of `D`.
- Hypothesis 5 is the hypothesis of that statement that `π` is a weak
  automorphic induction of `ξ`, and `ξ` is unitary because it is conjugate
  inverse (`Harris.IsConjugateInverse ξ`, a hypothesis of that statement;
  `HeckeConjugateInverse.isUnitary_of_isConjugateInverse`).
- Hypothesis 1: at almost every finite place the Euler polynomial of `π` is
  that of the induction of `ξ`, so its leading coefficient, which gives the
  central character at a uniformizer, has absolute value one; a Hecke
  character with this property at almost every place is unitary.
- Hypotheses 2 and 3 and `v ≠ c(v)` come from the first premise. The datum
  defines a one-place exact-stabilizer valid spaced problem with fields
  `F ⊆ D ⊆ Lg` and character `ξ`. Proposition 4.8 for it gives a cuspidal
  class `c` over `F` that is a weak automorphic induction of `ξ`, regular
  algebraic, conjugate self-dual and supercuspidal at `Ps.v`
  (`Harris.Proposition48Problem.HasSolution`). As weak automorphic inductions
  of one character, `π` and `c` have the same Euler polynomials at almost all
  places (`Langlands.Unramified.SpectralSystem.IsWeakInductionOf.sameEulerPolynomials`),
  so `π = c` by cuspidal spectral rigidity
  (`Langlands.Automorphic.CuspidalOperatorRealization.IsoClass.eq_of_sameEulerPolynomials`
  with `Langlands.Automorphic.Unramified.cuspidalSpectralRigidity`). Thus `π`
  is supercuspidal at `Ps.v`, and at its complex conjugate by conjugate
  self-duality (`Harris.conjugateSelfDualSupercuspidalConjPlace`). The place
  `Ps.v` lies above a prime that splits in the imaginary quadratic field
  `K₀` of the datum, so it is different from its conjugate
  (`Harris.splitPlaceNeConjPlace`).
- Hypothesis 4 is derived from the third premise, the uniqueness of the Weil
  side, as described on the page of
  `HenniartMonomialCyclicTransferExactStabilizerReductionStatement`: the
  restriction to `W_{L/E}` of the representation of `W_{L/F}` induced from
  `ξ ∘ τ_D` is irreducible (there is a single double coset, since `E` does
  not lie in `D`, and `ξ` is relatively regular), and an
  isomorphism `π ≅ π ⊗ (η ∘ det)` would make the induced representation
  equivalent to its twist by a character trivial on `W_{L/E}` and nontrivial
  on `W_{L/F}`.

Also known there, and not among the hypotheses: `π` is regular algebraic and
conjugate self-dual (since `π = c`), `ξ` is relatively regular, and the
restriction of the induced representation to `W_{L/E}` is irreducible.

Not known there: that `E` has a single place above `v`, and that the local
component of `π` at `v` is not isomorphic to its twist by the local
component of `η`. The datum controls the places of `Lg` above `v`, and `E`
need not lie in `Lg`.

## What the induction of Proposition 4.8 does not supply

The weak base change of `π` to `E` expected when `E` does not lie in `D` is a
weak automorphic induction to `E` of `ξ ∘ N_{DE/D}` from the compositum `DE`
inside `L`. The first premise solves the one-place exact-stabilizer valid
spaced problems: a base field, an inducing field and its normal closure over
the base (`IsNormalClosure`), which has a single place above the auxiliary
place and a single place above its conjugate (`HasUniquePlaceAbove`).

- When `E` lies in `Lg`, `E` is a prime cyclic step of the tower from `F` to
  `Lg`, and the problem over `E` with inducing field `DE` and character
  `ξ ∘ N_{DE/D}` is the Mackey child of the trivial double coset over `E`,
  a problem of the induction. The reduction applies the restricted statement
  in this case as well: the data of the statement do not include `Lg`, and excluding the
  case would be a hypothesis on the position of `E` relative to the Galois
  closure of `D`, not on the class.
- When `E` does not lie in `Lg`, the problem over `E` has fields
  `E ⊆ DE ⊆ Lg E`. It is not a problem of the induction over `F`, and its
  hypotheses at the auxiliary place can fail: since `E ∩ Lg = F`, the
  degree `[Lg E : E]` equals `[Lg : F]`; if `v` has a single place `w` in `E`
  and the completion `E_w` embeds into the completion of `Lg` at its place
  above `v`, the local degree of `Lg E / E` at `w` is `[Lg : F] / [E : F]`, so
  `Lg E` has `[E : F]` places above `w`, while the one-place hypotheses ask
  for a single place above the auxiliary place.

So the induction does not supply the weak base change when `E` lies neither
in `D` nor in `Lg`, and the statement is kept as a premise in the restricted
form above.

## Sources

J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the Advanced
Theory of the Trace Formula*, Annals of Mathematics Studies 120 (1989),
registered as `arthur-clozel-1989-base-change` (SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`):
Theorem III.4.2(a), printed p. 202 (PDF p. 216): for `E/F` cyclic of prime
degree and `π` cuspidal with `π ≇ π ⊗ η`, there is a unique `σ`-stable
representation `Π` induced from cuspidal lifting `π`, and `Π` is cuspidal;
Definition III.1.1, printed p. 199, for weak lifting.

M. Harris, *The local Langlands conjecture for `GL(n)` over a `p`-adic field,
`n < p`*, Invent. Math. 134 (1998), registered as
`harris-1998-local-langlands`: Proposition 4.8, printed p. 201, and its
proof, pp. 201–203.

The statement is derived: it is the existence clause of Theorem III.4.2(a),
in the Library's vocabulary of weak base change, for the classes that satisfy
the added hypotheses. Arthur and Clozel state no such restricted form.
