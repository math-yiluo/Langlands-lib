# Local supercuspidal supports under isobaric weak base change

```lean
Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalSupportStatement.{uK, uV, uF, uE, uP, uQ} : Prop
```

This `def` is a proposition: equality of local supercuspidal supports below
implies equality above, for two isobaric weak base changes at a finite place
with a single place above it, when all four supports consist of unitary
classes. This file states it and does not prove it.

## Hypotheses

- `F : Type uF` and `E : Type uE` are number fields, `E` is an `F`-algebra with
  `[IsGalois F E]` and `[IsCyclic (E ≃ₐ[F] E)]`, and the quotients
  `AdeleQuotient F` and `AdeleQuotient E` are compact.
- `A B : IsobaricData F` and `C D : IsobaricData E` are unitary (`IsUnitary`:
  every constituent is unitarizable), and
  `C.IsWeakBaseChangeOf.{uF, uE, uP, uQ} A` and
  `D.IsWeakBaseChangeOf.{uF, uE, uP, uQ} B` hold: equal ranks and arithmetic
  weak base change between attached spectral systems.
- `v : FinitePlace F` and `w : FinitePlacesAbove E v`, and every place of `E`
  above `v` equals `w`. The place `w` may be ramified over `v`.
- `p` is a prime, `KF KE : PadicField.{uK} p`,
  `hpF : residuePrime v = p`, `hpE : residuePrime w.1 = p`, and `αF`, `αE` are
  `ℚ_p`-algebra equivalences from `KF` and `KE` to the completions
  `padicFieldAt v hpF` and `padicFieldAt w.1 hpE` (the `letI` in each type
  installs the canonical `ℚ_p`-algebra structure of the completion, as in
  `HasLocalSupercuspidalSupport`). No compatibility between `αF` and `αE` is
  assumed: the hypothesis and the conclusion concern the two fields separately.
- `sA sB` are multisets of successor-rank labels `⟨r, π⟩` of supercuspidal
  classes of `GL_{r+1}(KF)` and `sC sD` the same over `KE`, with
  `A.HasLocalSupercuspidalSupport.{uF, uP, uK, uV} v hpF KF αF sA`, likewise
  `B` with `sB`, and `C`, `D` with `sC`, `sD` at `w.1` through `αE` at
  `.{uE, uQ, uK, uV}`. Each relation enumerates the global constituents with
  multiplicity, attaches an actual local component to each, and adds their
  supercuspidal supports.
- `IsobaricData.IsUnitarySupport KF sA`, `… KF sB`, `… KE sC`, `… KE sD`
  (module `Langlands.Automorphic.IsobaricUnitarySupport`): every class in the
  four supports is unitarizable.

## Conclusion

`sA = sB → sC = sD`: if the supports below agree as multisets, so do the
supports above, with all multiplicities.

## Relation to the constituent comparison

The statement contains, as mathematics, `IsobaricWeakBaseChangeLocalConstituentsStatement`
(module `Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalConstituentsStatement`),
which assumes that every constituent has a supercuspidal component at `v`
(below) or `w` (above) and compares the multisets
`IsobaricData.localConstituentsAt`. For a supercuspidal component the support
is the component itself, a single class; the component of a unitarizable
cuspidal constituent is unitarizable; so the supports are unitary and are the
multisets of local constituents, relabeled. Neither the containment nor the
relabeling is proved here. The present statement drops the assumption on the
local components: the isobaric data may have several cuspidal constituents
(the constituents of `IsobaricData` are always cuspidal classes), and at the
selected places their local components may be inductions of several unitary
supercuspidal classes. The case of singleton supports recovers the
constituent comparison.

## Derivation

`IsobaricWeakBaseChangeLocalSupportPairCountStatement` (module
`Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalSupportPairCountStatement`)
counts, for a Hecke character `κ` of `F` with kernel the norm group of `E`, the
pairs of the lower supports agreeing after a twist by a power of the local
component `κ_v`, and equates the sum of these counts with the number of equal
pairs of the upper supports. Apply it to `(A, A; C, C)`, `(A, B; C, D)` and
`(B, B; D, D)`, with one `κ`. If `sA = sB`, the three lower sums coincide, so
writing `N(X, Y)` for the number of equal pairs in `X × Y`,
`N(sC, sC) = N(sC, sD) = N(sD, sD)`. Then
`Σ_ρ (m_C(ρ) − m_D(ρ))² = N(sC, sC) + N(sD, sD) − 2 N(sC, sD) = 0`, where
`m_C` and `m_D` are the multiplicity functions of `sC` and `sD`, and so
`sC = sD`. The count itself is derived as in the page of
`IsobaricWeakBaseChangeLocalConstituentsStatement`, by orders at `s = 0` of
gamma factors of pairs in the comparison of global functional equations
(Arthur–Clozel 1989, Chapter III, §§1–3; Henniart–Herb 1995, §8.16), with the
local components now unitary inductions of unitary supercuspidal classes, whose
pair factors are products of those of the supercuspidal pairs. This derivation
is described, not checked here.

## Why the supports are unitary

The derivation uses a formula for pairs of unitary supercuspidal classes. For
supercuspidal classes `x` and `y`, the order at `s = 0` of the gamma factor
`γ(s, x × y∨, ψ)` is the order of the pole of `L(s, x × y∨)` at `0` minus the
order of the pole of the reflected factor `L(1 − s, x∨ × y)` at `s = 0`. When
`x` and `y` are unitary, the first order is `1` if `x ≅ y` and `0` otherwise,
and the second is `0`, because the poles of these pair factors lie on the line
`Re s = 0` (Jacquet–Piatetski-Shapiro–Shalika 1983, Proposition (8.1)).

Classes that are not unitary need more care. Take `x = ρ ν^a` and `y = ρ ν^b`,
where `ν = |det|` and `a` and `b` are real exponents. The first order is `1`
exactly when `a = b`. The reflected factor has a pole at `s = 0` when
`a − b = 1`. So extending the formula beyond unitary supports requires control
of the differences of the exponents. For the complementary series
`ν^t × ν^(−t)` of `GL₂` with `0 < t < 1/2`, these differences stay below `1`,
and there the order at `s = 0` still counts equal pairs.

The four `IsUnitarySupport` hypotheses keep the statement within the scope of
the formula. The supports to which the statement is applied, in the comparison
of cyclic base change for unitary supports
(`IsobaricData.CyclicBaseChangeUnitarySupportComparisonStatement`), consist of
unitary classes.

## Universes

`uK` is the universe of the p-adic fields `KF` and `KE`, `uV` that of the
genuine supercuspidal classes, `uF` and `uE` those of the number fields, and
`uP` and `uQ` those of the spectral presentations over `F` and `E`, used both
by the weak base change relations and by the support relations. The order
`uK, uV, uF, uE, uP, uQ` is that of
`IsobaricData.CyclicBaseChangeUnitarySupportComparisonStatement`.
