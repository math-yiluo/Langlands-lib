# Proof: affine roots of type R1 and specialness at a quasi-split Chevalley point

Lean module: `Langlands.Geometry.Building.QuasiSplitChevalleyAffineRootsProof`.

This module proves the Library statement
`Langlands.Geometry.Building.QuasiSplitChevalleyAffineRootsStatement` as the theorem
`quasiSplitChevalleyAffineRoots`. The statement covers the following data:
- `k` with a surjective integer valuation `v` and henselian valuation ring, and `K/k` finite
  Galois;
- `B : IntegerValuationBuildingData v G`;
- a Galois-compatible pinning `P` whose closed torus represents the centralizer of `B.S`.

Let `o = B.chevalleyPoint hv hH P hj hjc` be the Chevalley point. The statement asserts two
things. First, for a relative root `a` of type R1 and an absolute root `β` over `a`, an affine
functional with derivative `rootForm B.i a` is an affine root exactly when its value at `o`
lies in `henselianValueStep hv hH (rootOrbitField k K P.inclusion β) · ℤ`. Second, `o` is a
special point of `B.affineRoots`. These are Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Fact 6.5.1(1) and the last assertion of Proposition 6.4.11, at the Chevalley
valuation.

## Route

The proof does not use the Θ-invariance of a Chevalley–Steinberg system (KP Lemma 2.9.14).
Its key notion is a zero root value: a rational point of a root group `U_a(k)` whose value at
`o` is `0` (`KPApartmentData.HasZeroRootValue`, module `ApartmentZeroRootValue`).

1. Zero values at the restrictions of simple roots of the pinning.
   - Type R1, when `2a` is not a relative root (`QuasiSplitChevalleySimpleZeroValue`): the
     Galois-fixed product of the points `x_β(1)` over the simple roots `β` restricting to `a`
     descends to `U_a(k)` and has value zero.
   - Type R2, when `2a` is a relative root (`QuasiSplitChevalleyMultipliableZeroValue`): an
     `SU₃`-type element `[[1, q₁, q₂], [0, 1, σ q₁], [0, 0, 1]]` with `ω(q₂) = 0` is built in
     the `A₂` piece of two simple roots over `a`. It is induced over the Galois orbit of pieces,
     descends to `U_a(k)`, and has value zero.
2. Propagation (`QuasiSplitChevalleyZeroValueAssembly`).
   - A zero value at a root gives a reflection fixing `o` (`exists_reflection`).
   - The simple relative roots of an adapted generic cocharacter are restrictions of simple
     roots of the pinning (`exists_genericCocharacter_simple_restrict`, module
     `CompatiblePinningSimpleRestriction`).
   - Induction along simple reflections (`induction_simpleRelativeRoots`, module
     `RelativeSimpleReflectionInduction`) transports zero values to every nondivisible
     relative root, at the root or its double.
3. Conclusion (`affineRoots_and_isSpecialPoint_of_simple`).
   - Clause 1 holds because the values of `U_a(k) - {1}` at `o` are the root-field values
     shifted by one constant, and a zero value puts that constant in the value lattice.
   - Clause 2 follows from the specialness of the split Chevalley origin over `K`
     (`splitChevalleyAffineRoots`) through `isSpecialPoint_of_rootJumpDescent`. The zero values
     supply the required root points.

## Lean proof

```
intro k K _ _ _ _ _ G _ v hv hH B P hj hjc
refine IntegerValuationBuildingData.affineRoots_and_isSpecialPoint_of_simple hv hH P B hj hjc
  fun α a hα => ?_
by_cases h2 : 2 • a ∈ relativeRoots B.i
· exact B.hasZeroRootValue_chevalleyPoint_of_simple_of_two_mem hv hH P hj hjc α a hα h2
· exact Or.inl (B.hasZeroRootValue_chevalleyPoint_of_simple_of_two_not_mem hv hH P hj hjc α a hα h2)
```

`affineRoots_and_isSpecialPoint_of_simple` has the conclusion of the statement for the given
`B` and `P`. Its hypothesis is a zero value at `a` or at `2a` for every restriction `a` of a
simple root `α` of the pinning. The two cases of that hypothesis are
`hasZeroRootValue_chevalleyPoint_of_simple_of_two_mem` and
`hasZeroRootValue_chevalleyPoint_of_simple_of_two_not_mem`.

## Modules of the proof

- `Langlands.Geometry.Building.ApartmentZeroRootValue`: zero root values, their Weyl transport
  and their reflections.
- `Langlands.GroupScheme.Rational.RelativeSimpleReflectionInduction`: induction on
  nondivisible relative roots along simple reflections of given reflection data.
- `Langlands.GroupScheme.Rational.CompatiblePinningSimpleRestriction`: a generic cocharacter
  whose simple relative roots are restrictions of simple roots of the pinning.
- `Langlands.Geometry.Building.QuasiSplitChevalleyZeroValueAssembly`: both clauses from zero
  values at simple restrictions.
- `Langlands.Geometry.Building.QuasiSplitChevalleySimpleZeroValue`: the R1 zero values.
- `Langlands.GroupScheme.TernaryUpperUnipotent`: identities for upper unipotent matrices in
  `SL₃`.
- `Langlands.Geometry.Building.QuasiSplitChevalleyMultipliableZeroValue`: the R2 zero values.
