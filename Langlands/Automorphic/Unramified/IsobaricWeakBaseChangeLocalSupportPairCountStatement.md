# Pair count of local supercuspidal supports under isobaric weak base change

```lean
Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalSupportPairCountStatement.{uK, uV, uF, uE, uP, uQ} : Prop
```

This `def` is a proposition: an identity of integer counts of pairs, from which
`IsobaricWeakBaseChangeLocalSupportStatement` (module
`Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalSupportStatement`)
follows. This file states it and does not prove it.

## Hypotheses

All hypotheses of `IsobaricWeakBaseChangeLocalSupportStatement` except
`sA = sB`, in the same order: a cyclic extension `E/F` of number fields with
compact adele quotients; unitary isobaric data `A`, `B` over `F` and `C`, `D`
over `E` with `C.IsWeakBaseChangeOf.{uF, uE, uP, uQ} A` and
`D.IsWeakBaseChangeOf.{uF, uE, uP, uQ} B`; a finite place `v` of `F` with a
unique place `w` above it; a prime `p`, p-adic fields `KF KE : PadicField.{uK} p`
identified with the completions at `v` and `w` by `αF` and `αE`; local
supercuspidal supports `sA`, `sB` of `A`, `B` at `v` and `sC`, `sD` of `C`, `D`
at `w` (`HasLocalSupercuspidalSupport` at `.{uF, uP, uK, uV}` and
`.{uE, uQ, uK, uV}`); and `IsobaricData.IsUnitarySupport` for all four. Then,
last, a Hecke character `κ : HeckeCharacter F` with `κ.HasNormKernel E`: `κ`
takes the value `1` exactly on the image of the idele class norm from `E`.

## The local twists

For `i : Fin (Module.finrank F E)` the statement sets

```lean
χ i := PadicField.ConductorTransport.quasicharacter (padicFieldAt v hpF) KF αF.symm
  (quasicharacterAt v hpF ((κ ^ (i : ℕ)).finiteComponent v))
```

that is, the component of `κ ^ i` at `v` (`HeckeCharacter.finiteComponent`, a
continuous character of the units of the completion), read as a quasicharacter
of the canonical p-adic field `padicFieldAt v hpF`
(`CompletionPadic.quasicharacterAt`) and transported to `KF` by composing with
`αF` on units (`PadicField.ConductorTransport.quasicharacter` along `αF.symm`).
A label `⟨r, π⟩` is twisted to `⟨r, Correspondence.supercuspidalTwist KF (χ i) π⟩`,
where `supercuspidalTwist KF χ π` is the class of `π ⊗ (χ ∘ det)` (module
`Langlands.Correspondence.SupercuspidalOperationRealization`). No finite-order
hypothesis is needed: the twist is defined for every continuous quasicharacter.

## Conclusion

With decidable equality from classical logic,

```lean
∑ i : Fin (Module.finrank F E),
    ((sA.map fun x => ⟨x.1, supercuspidalTwist KF (χ i) x.2⟩).map
      fun x => (sB.count x : ℤ)).sum =
  (sC.map fun x => (sD.count x : ℤ)).sum
```

For multisets `X`, `Y` of one type, `(X.map fun x => (Y.count x : ℤ)).sum` is
the number `N(X, Y)` of pairs `(x, y)` of occurrences, `x` in `X` and `y` in
`Y`, with `x = y`, counted with multiplicity. So the left side is the number of
triples `(x, y, i)` with `x` in `sA`, `y` in `sB`, `0 ≤ i < [E : F]` and
`x ⊗ κ_v^i ≅ y` (the twist keeps the rank, and equality of labels is equality
of rank and class), and the right side is the number of pairs `(x′, y′)` in
`sC × sD` with `x′ = y′`.

## Derivation

The identity is the local form, at the place `v`, of the comparison of pair
Rankin–Selberg factors under weak base change: at almost all places the Euler
factors of `C × D^∨` over `E` match the product over `i` of those of
`(A ⊗ κ^i) × B^∨` over `F` (Arthur–Clozel 1989, Chapter III, §§1–3), and the
comparison of global functional equations with auxiliary twists
(Henniart–Herb 1995, §8.16) localizes the equality of orders at `s = 0` of the
gamma factors to `v`, where the unique place `w` gives a single term above.
The local component of a unitarizable constituent whose support consists of
unitary supercuspidal classes is the unitary induction of those classes, its pair
gamma factors are the products of those of the supercuspidal pairs. For
supercuspidal classes `x` and `y`, the order at `s = 0` of
`γ(s, x × y∨, ψ)` is the order of the pole of `L(s, x × y∨)` at `0` minus that
of the reflected factor `L(1 − s, x∨ × y)` at `s = 0`. For unitary `x` and `y`
the poles of both pair factors lie on `Re s = 0` (Jacquet–Piatetski-Shapiro–Shalika
1983, Proposition (8.1)). So the order is `1` if `x ≅ y` and `0` otherwise.
Summing over the occurrences gives the two counts. The same method, for
components that are themselves supercuspidal, is the derivation recorded for
`IsobaricWeakBaseChangeLocalConstituentsStatement`. This derivation is
described, not checked here.

The unitarity of the supports is what the last step uses. Take classes
`ρ ν^a` and `ρ ν^b`, where `ν = |det|` and `a` and `b` are real exponents.
Their reflected factor has a pole at `s = 0` when `a − b = 1`. Outside unitary
supports the count therefore needs control of the differences of the
exponents. For the complementary series `ν^t × ν^(−t)` of `GL₂` with
`0 < t < 1/2`, these differences stay below `1`, and the order at `s = 0` still
counts equal pairs.

## From the count to the support statement

Apply the count with one `κ` to `(A, A; C, C)`, `(A, B; C, D)` and
`(B, B; D, D)`. If `sA = sB` the three left sides agree, so
`N(sC, sC) = N(sC, sD) = N(sD, sD)`, and
`Σ_ρ (m_C(ρ) − m_D(ρ))² = N(sC, sC) + N(sD, sD) − 2 N(sC, sD) = 0` for the
multiplicity functions `m_C`, `m_D` of `sC`, `sD`; hence `sC = sD`. A Hecke
character `κ` with `κ.HasNormKernel E` exists for every cyclic extension `E/F`
of number fields: this is the first clause of
`HeckeCharacter.CyclicNormKernelCharacterStatement`, proved by the theorem
`HeckeCharacter.cyclicNormKernelCharacter` (module
`Langlands.Global.Arithmetic.CyclicNormKernelCharacterProof`).

## Universes

As for `IsobaricWeakBaseChangeLocalSupportStatement`: `uK` for the p-adic fields,
`uV` for the genuine supercuspidal classes, `uF` and `uE` for the number fields,
`uP` and `uQ` for the spectral presentations over `F` and `E`, in the order
`uK, uV, uF, uE, uP, uQ`.
