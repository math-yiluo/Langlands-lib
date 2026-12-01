# Proof: the two places above a split place are conjugate

The module `Langlands.Shimura.Unitary.SplitPlaceConjugatePair` proves
`SplitPlaceConjugatePairStatement.{u, v}`, defined in the module
`Langlands.Shimura.Unitary.HarrisEvenOnePlaceDatumStatement`, as the theorem
`Langlands.Shimura.FiniteUnitary.splitPlaceConjugatePair`, for all universes `u`, `v`
of the two fields. No hypothesis is added to the statement.

## The statement

Let `E` be a totally real number field and `K` a CM field with `[K : E] = 2`. Let `v₀`
be a finite place of `E` that is split in `K` (`IsSplitPlace E K v₀`): there is a
`SplitPlaceIdentification E K v₀`, an `E_{v₀}`-algebra isomorphism
`C.equiv : E_{v₀} ⊗_E K ≅ E_{v₀} × E_{v₀}` carrying the induced conjugation
`localConjugation E K v₀` to the swap of the two factors. For every finite place `w` of
`K` above `v₀`, with `w̄ = Harris.conjPlace K w` its complex conjugate, the theorem
gives `w ≠ w̄`, that `w̄` lies above `v₀`, and that every place of `K` above `v₀` is `w`
or `w̄`.

## Complex conjugation is the conjugation over `E`

`complexConj_eq_cmConjugation` states that the complex conjugation
`IsCMField.complexConj K` agrees with `cmConjugation E K`, the automorphism of `K` over
`E` of the module `Langlands.Shimura.Unitary.CMData`. It holds by definition:
`cmConjugation E K` is built from `IsCMField.complexConj K` for the CM structure
`IsCMField.ofCMExtension E K`, and two CM structures on `K` are equal because
`IsCMField` is a proposition. In particular complex conjugation fixes the image of `E`
(`(cmConjugation E K).commutes`).

## The conjugate place lies above `v₀`

`conjPlace_liesOver_of_liesOver` proves that `w̄` lies above `v₀` when `w` does. The
ideal of `w̄` is the preimage of the ideal of `w` under the automorphism of `𝓞 K`
induced by complex conjugation (`RingOfIntegers.mapRingEquiv`), and this automorphism
fixes the image of `𝓞 E`; so the contraction of the ideal of `w̄` to `𝓞 E` is that of
`w`, the ideal of `v₀`. This is the argument of the Library lemma
`conjPlace_liesOver_of_isTotallyReal` (module
`Langlands.Shimura.Unitary.HarrisCMCompositeSplitCenterProof`), which is stated for an
intermediate field of a CM field; here `E` is an abstract field with an algebra map to
`K`.

## Conjugation on the completions

`conjCompletionEquiv w : K_{w̄} ≅ K_w` is the ring isomorphism of the completions
induced by complex conjugation (module `HarrisCMCompositeSplitCenterProof`); it is
continuous (`continuous_conjCompletionEquiv`) and sends the image of `k ∈ K` in
`K_{w̄}` to the image of its conjugate in `K_w` (`conjCompletionEquiv_algebraMap`).

- `conjCompletionEquiv_completionMap_of_liesOver`: for `s ∈ E_{v₀}`,
  `conjCompletionEquiv w` sends the image of `s` in `K_{w̄}` to the image of `s` in `K_w`
  (images under `FiniteExtension.completionMap`). Both sides are continuous in `s`, and
  they agree on the dense image of `E` in `E_{v₀}`
  (`HeightOneSpectrum.denseRange_algebraMap`) by `conjCompletionEquiv_algebraMap` and
  because conjugation fixes `E`.
- `conjCompletionEquiv_completedCenterMap_of_liesOver`: for `z ∈ E_{v₀} ⊗_E K`,
  `conjCompletionEquiv w (completedCenterMap E K v₀ w̄ z)` equals
  `completedCenterMap E K v₀ w (localConjugation E K v₀ z)`. On a pure tensor `s ⊗ k`
  both sides are the image of `s` times the image of the conjugate of `k`
  (`completedCenterMap_tmul`, `localConjugation_tmul` and the previous item); both
  sides are additive.

## A place above a split place is not self-conjugate

`not_conjugation_compatible_of_isSplitPlace`: if `v₀` is split and `w` lies above `v₀`,
there is no ring automorphism `c` of `K_w` with
`π(localConjugation E K v₀ z) = c(π z)` for all `z`, where
`π = completedCenterMap E K v₀ w`. Take `C` from `IsSplitPlace` and the two idempotents
`x = C.equiv⁻¹(1, 0)` and `y = C.equiv⁻¹(0, 1)`. Since `C.equiv` turns the conjugation
into the swap, the conjugation exchanges `x` and `y`; also `x + y = 1` and `x y = 0`.
Put `a = π x` and `b = π y`. Then `a + b = 1`, `a b = 0`, `b = c(a)` and `a = c(b)`. In
the field `K_w`, `a b = 0` makes `a` or `b` zero, and then the other is zero as well,
being its image under `c`; so `1 = a + b = 0`, which is false.

`ne_conjPlace_of_isSplitPlace` deduces `w ≠ w̄`. If `w = w̄`, then
`c = conjCompletionEquiv w`, now an automorphism of `K_w`, satisfies the compatibility
above by `conjCompletionEquiv_completedCenterMap_of_liesOver`. In Lean the equality
`w = w̄` is substituted into an auxiliary statement quantified over a place `w'` above
`v₀` with an isomorphism `K_{w'} ≅ K_w`, so that the completion at `w̄` becomes the
completion at `w`.

## At most two places

`splitPlaceConjugatePair` assembles the three conclusions. The Library lemma
`placesAbove_eq_or_eq_of_finrank_eq_two` (module
`HarrisCMCompositeSplitCenterProof`) states that, for an extension of number fields of
degree two, two distinct places above a finite place are all the places above it. With
`[K : E] = 2` (`IsQuadraticExtension.finrank_eq_two`) and the distinct places `w` and
`w̄` above `v₀`, every place of `K` above `v₀` is `w` or `w̄`.

## Relation to the usual argument

The page `HarrisEvenOnePlaceDatumStatement.md` sketches the usual argument: complex
conjugation generates the Galois group of `K/E`, which permutes the places above `v₀`
transitively, and a split place has exactly two. The Lean proof uses neither Galois
transitivity nor a count of places from the splitting: it obtains `w ≠ w̄` from the
idempotents of the split completed centre, and the exhaustion from the bound on the
sum of the local degrees.
