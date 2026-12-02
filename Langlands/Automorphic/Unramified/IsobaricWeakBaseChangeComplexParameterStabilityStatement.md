# Complex-place parameters of an isobaric weak base change above one place (statement)

Module `Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeComplexParameterStabilityStatement`,
namespace `Langlands.Automorphic.Unramified`. It contains one proposition definition and no
proof: `IsobaricWeakBaseChangeComplexParameterStabilityStatement.{uF, uE, uV, uW}`.

In words: let `E/F` be a Galois extension of number fields and `D` isobaric data over `E` that
is a weak base change of isobaric data over `F`. Let `v` be a complex place of `F`. Then the
parameters of `D` at the places of `E` above `v`, all read through the same identification of
`F_v` with `ℂ`, are equal up to order.

## Setting and notation from the Library

- `IsobaricData.IsWeakBaseChangeOf DE DF` (module
  `Langlands.Automorphic.Unramified.IsobaricWeakTransfer`): the ranks agree and some spectral
  system attached to `DE` is an arithmetic weak base change of some spectral system attached
  to `DF`, that is, the Satake parameters match at almost all places.
- `D.HasComplexPlaceParameter w ds` (module `Langlands.Automorphic.IsobaricComplexPlaceParameter`):
  `ds` is, up to order, the concatenation of standard-module parameters at `w` of the cuspidal
  constituents of `D`, with multiplicities. The action at a complex place is read in the
  coordinate `F_v ≅ ℂ` given by the embedding the Library attaches to the place.
- `InfinitePlacesAbove E v` is the type of infinite places of `E` above `v`;
  `complexPlaceAbove v w` (module
  `Langlands.Automorphic.Unramified.ComplexPlaceParameterTransport`) is `w` as a complex
  place of `E`. `complexPlaceParameterTransport v w ds` is `ds` when the embedding of `w`
  restricts to the embedding of `v`, and the list of the conjugate characters
  `z ↦ χ(z̄)` (weights negated, exponents kept) otherwise; it reads a parameter at `w` in the
  coordinate of `v`, and is an involution (`complexPlaceParameterTransport_involutive`).

## Statement

`IsobaricWeakBaseChangeComplexParameterStabilityStatement`: for every Galois extension `E/F`
of number fields with compact adele quotients, all `DE : IsobaricData E` and
`DF : IsobaricData F` with `IsWeakBaseChangeOf DE DF`, every complex place `v` of `F`, all
places `w`, `w'` of `E` above `v`, and all lists `ds`, `ds'`, if `DE` has the parameter `ds` at
`w` and `ds'` at `w'`, then `complexPlaceParameterTransport v w ds` is a permutation of
`complexPlaceParameterTransport v w' ds'`.

For `w = w'` the statement says that the parameter of `DE` at one place is unique up to order.
The datum `DF` is arbitrary isobaric data; no cuspidality, unitarity or local condition is
assumed.

## Why the statement is true

1. *Galois stability of `DE`.* For `τ` in `Gal(E/F)`, the conjugate `DE^τ` is again a weak
   base change of `DF`: `isobaricWeakBaseChangeEquivariance` (module
   `Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeEquivarianceProof`) with the
   identity of `F` and `τ` on `E`. Two weak base changes of the same data are equal:
   `IsobaricData.IsWeakBaseChangeOf.unique_of_eulerConstituentRecovery` (module
   `Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeUniquenessProof`), whose premise,
   the recovery of Euler constituents `CuspidalEulerConstituentRecoveryStatement`, is the
   third part of the proved theorem `cuspidalSpectralRigidity`. So `DE^τ = DE` (the module
   `Langlands.Automorphic.Unramified.CuspidalWeakBaseChangeGaloisStability` follows the same
   pattern for a cuspidal weak base change).
2. *Moving the place.* Above a complex place the Galois group acts simply transitively on the
   places of `E` (`galoisPlacesAboveEquiv`, module
   `Langlands.Automorphic.Unramified.CyclicWeakBaseChangeComplexPlaceComparisons`). Choose `τ`
   with `w' = τ^{−1} w`. If a cuspidal class has the parameter `x` at `w'`, its conjugate by
   `τ` has at `w` the parameter `complexPlaceParameterTransport v w (complexPlaceParameterTransport v w' x)`
   (`hasComplexPlaceParameter_galoisConj`, same module). Applied to the constituents of `DE`,
   this gives the parameter `complexPlaceParameterTransport v w (complexPlaceParameterTransport v w' ds')`
   for `DE^τ = DE` at `w`.
3. *Uniqueness at one place.* Two parameters of one cuspidal realization at a complex place
   are permutations of each other (`CuspidalOperatorRealization.complexPlaceParameters_perm`,
   module `Langlands.Automorphic.CuspidalComplexPlaceParameterUniqueness`). Two enumerations of
   the constituents of `DE` differ by a permutation, so the same holds for the aggregate
   parameters of `DE` at `w`. Hence `ds` is a permutation of the list of item 2, and applying
   the involution `complexPlaceParameterTransport v w`, which commutes with permutations, gives
   the statement.

## Provenance

Derived content, formulated for this Library: the statement and the argument assemble the
Library's equivariance and uniqueness of isobaric weak base change and its Galois transport
of complex-place parameters. Its two global ingredients are in Arthur–Clozel, *Simple
algebras, base change, and the advanced theory of the trace formula*, 1989, Chapter 3: the
uniqueness of the weak lift of a representation induced from cuspidal (Theorem 4.2(c),
printed p. 202) and the compatibility of lifting with Galois conjugation, "if `Π` lifts `π`,
`Π^τ` lifts `π^τ`" (Proposition 4.4(iii), printed p. 210).

## Use

A premise of
`Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityReductionStatement`:
there the parameters of `DE` at the `[E : F]` places above `v` enter the archimedean gamma
factors together, and this statement makes them `[E : F]` copies of one list.
