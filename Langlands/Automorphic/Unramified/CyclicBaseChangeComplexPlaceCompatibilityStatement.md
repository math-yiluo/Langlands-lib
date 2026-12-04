# Cyclic weak base change over a CM field at complex places (statement)

Module `Langlands.Automorphic.Unramified.CyclicBaseChangeComplexPlaceCompatibilityStatement`,
namespace `Langlands.Automorphic.Unramified`. It contains one proposition definition and no
proof: `CyclicBaseChangeComplexPlaceCompatibilityStatement.{uF, uE, uV, uW}`.

For a cuspidal realization over a CM field `F` with unitary central character and a unitary
isobaric weak base change of it along a cyclic extension `E/F` of any degree, the complex-place
parameters correspond: a list is a parameter downstairs at `v` exactly when its transport is a
parameter upstairs at a place `w` above `v`.

## Quantifiers and hypotheses

1. Quantify over number fields `F : Type uF` and `E : Type uE` with
   `NumberField.IsCMField F`, `[Algebra F E]`, `IsGalois F E` and a cyclic group
   `E ≃ₐ[F] E`. Both additive adele quotients carry compactness instances. Nothing is assumed
   about the degree `[E : F]`. The CM assumption makes `F` totally complex, and then `E` is
   totally complex as well.
2. Quantify over `r : ℕ`, `S : CuspidalOperatorRealization F r` (a cuspidal realization of
   matrix rank `r + 1`) and `D : IsobaricData E`.
3. The hypotheses, in order:
   - `ClassFieldTheory.Global.RelativeWeilGroup.HasUnitaryCentralCharacter S`: `S` has a
     central character with values of absolute value `1`;
   - `D.IsUnitary`: every constituent of `D`, a positive-rank cuspidal class over `E`, is
     unitarizable (the cuspidal data of Arthur–Clozel's representations induced from cuspidal,
     Definition III.4.1);
   - `IsobaricData.IsWeakBaseChangeOf.{uF, uE, uV, uW} D` of the singleton
     `IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass)`: the total
     ranks agree, and some spectral system attached to `D` (presentations in universe `uW`)
     is an arithmetic weak base change, at almost all finite places, of some spectral system
     attached to the singleton (presentations in universe `uV`).
4. Conclusion: for every complex place `v` of `F`, every `w : InfinitePlacesAbove E v.1` and
   every `ds : List ComplexCharacterData`,

   ```lean
   IsobaricData.HasComplexPlaceParameter
       (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass)) v ds ↔
     D.HasComplexPlaceParameter (complexPlaceAbove v w) (complexPlaceParameterTransport v w ds)
   ```

The universe parameters are `uF`, `uE`, `uV`, `uW` in this order; `uV` and `uW` occur only in
the weak base change relation. The statement assumes neither regular algebraicity nor
conjugate self-duality on either side, and no condition at finite places beyond weak base
change.

## Parameters and coordinates

Both sides use `IsobaricData.HasComplexPlaceParameter` (module
`Langlands.Automorphic.IsobaricComplexPlaceParameter`): isobaric data have the parameter `ds`
at a complex place when some enumeration of their constituents has literal parameter lists at
that place whose concatenation is a permutation of `ds`. For the singleton of a cuspidal class
`c`, `IsobaricData.hasComplexPlaceParameter_ofCuspidal` gives
`(ofCuspidal c).HasComplexPlaceParameter v ds ↔ ∃ ds', c.HasComplexPlaceParameter v ds' ∧ ds.Perm ds'`.
A block of `ComplexCharacterData` is the character `z ↦ (z / ‖z‖)^m ‖z‖^(2s)` of `ℂˣ` with
integer weight `m` and complex exponent `s`; the cuspidal parameter predicate embeds the
normalized complex principal series of these blocks into the realization.

The completions at `v` and at `w` are identified with `ℂ` by their selected embeddings, and
the completed inclusion is then the identity or complex conjugation. `complexPlaceAbove v w` is
`w` as a complex place of `E`; `complexPlaceParameterTransport v w ds` (module
`Langlands.Automorphic.Unramified.ComplexPlaceParameterTransport`) is `ds` in the first case
and `ds.map ComplexCharacterData.conj` in the second, where `conj` precomposes the character
with `z ↦ z̄` (negated weight, same exponent).

## Source and scope

James Arthur and Laurent Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula*, Annals of Mathematics Studies 120, Princeton University Press, 1989
(`arthur-clozel-1989-base-change`):

- Chapter 3, Definition 1.1 and Definition 1.2, printed p. 199 (PDF p. 213): weak base change
  lifting by the Hecke eigenvalues at almost all finite places, and strong lifting, which asks
  that at every place `w | v`, finite or infinite, the component at `w` be the local base
  change lift of the component at `v`.
- Definition 4.1 and Theorem 4.2, printed p. 202 (PDF p. 216): representations induced from
  cuspidal unitary data; weak lifting for `E/F` cyclic of prime degree.
- Theorem 5.1, printed pp. 212–213 (PDF pp. 226–227): under the assumptions of Theorem 4.2, a
  weak lift between representations induced from cuspidal is a strong lift.

At a complex place `v` the completion `E ⊗_F F_v` is a product of copies of `ℂ`, and the local
base change lift at `w | v` is the component at `v` read through the completed inclusion. For a
cuspidal source this is the conclusion above. The proposition is derived from Theorem 5.1 in
two directions:

- *No special places.* The restricted form
  `RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement` (module
  `Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityStatement`)
  has the same conclusion under further hypotheses: `[E : F]` prime, a finite place `v₀` of
  `F` with `v₀ ≠ Harris.conjPlace F v₀`, a single place of `E` above `v₀` and above its
  conjugate, and supercuspidal components of `S` at both. With the same universe parameters,
  the present proposition implies it by forgetting these hypotheses.
- *Every cyclic degree.* Arthur and Clozel state Theorem 5.1 for prime degree. The
  proposition here is stated for every cyclic degree. The argument of
  `restrictedCyclicBaseChangeComplexPlaceCompatibilityReduction` (module
  `Langlands.Automorphic.Unramified.RestrictedCyclicBaseChangeComplexPlaceCompatibilityReductionProof`),
  which compares archimedean gamma factors of pairs with Hecke characters instead of trace
  formulas, binds the finite place, the places above it and both supercuspidal hypotheses to
  `_`, and uses the primality of `[E : F]` only through `[E : F] ≠ 0`; its six input
  statements and `HeckeCharacter.cyclicNormKernelCharacter` assume a cyclic Galois extension
  of any degree.

The CM hypothesis on `F` remains: that argument twists by Hecke characters of prescribed
anticyclotomic infinity type, obtained from `cmUnramifiedInfinityRealization` (module
`Langlands.Global.Arithmetic.CMUnramifiedInfinityProof`).
