# Invertible bounded constructible complexes on a separably closed point

The module `Langlands.Correspondence.Laumon.GeometricPointInvertible` determines the bounded
constructible `ℚ̄_ℓ`-complexes on `Spec K`, for a separably closed field `K` of characteristic
`p ≠ ℓ`, that are invertible for the derived tensor product: they are the shifts `𝟙⟦m⟧` of the
unit. The complexes live in the derived category of `Mod_{Spec K}`, the module objects over the
condensed ring `ℚ̄_ℓ` on the pro-étale site of `Spec K`.

## Origin

In SGA 4½, *Sommes trig.*, Proposition 4.3(i), pp. 196–197, the cohomology
`H_c^*(𝔾_m ⊗ k̄, K_χ ⊗ Lψ)` of a nontrivial Kummer line twisted by an Artin–Schreier line is
shown to have rank one, in a single degree: the vanishing outside degree one comes from the
ramification of the sheaf, and the dimension from the Euler–Poincaré characteristic `-1`,
computed with the Swan conductors. A different route to the same conclusion, which is not the
one of that proof, is to exhibit a second complex whose tensor product with the first is a line;
the conclusion is then linear algebra over `ℚ̄_ℓ`: if two bounded complexes of
finite-dimensional vector spaces have a tensor product of total dimension one, each has total
dimension one. This module proves that linear algebra statement in the form in which the Library
holds complexes on a geometric point. It contains no statement about Kummer or Artin–Schreier
lines.

## Statements

Abstract part, in a preadditive monoidal category `C` with a shift by `ℤ` whose tensor product is
additive in each variable (`MonoidalPreadditive`):

- `CategoryTheory.ShiftDecomposition.isoOfUnique`: a decomposition of `P` into shifts of `E`
  whose index type has at most one element, together with an index `j`, is an isomorphism
  `P ≅ E⟦deg j⟧`.
- `CategoryTheory.ShiftDecomposition.exists_iso_shift_of_tensor_iso`: let `L` be a nonzero object
  all of whose nonzero endomorphisms are invertible, and suppose no `E⟦a⟧ ⊗ E⟦b⟧` is zero. If `P`
  and `P'` are finite direct sums of shifts of `E` and `P ⊗ P' ≅ L`, then `P ≅ E⟦a⟧` and
  `P' ≅ E⟦b⟧` for some integers `a`, `b`.

On the point, in the namespace `AlgebraicGeometry.ProEtale.CondensedRing`, with `K` a separably
closed field (and `𝟙` the unit of the derived category of `Mod_{Spec K}` unless said otherwise):

- `isIso_of_ne_zero_end_tensorUnit_point`, `one_ne_zero_end_tensorUnit_point`: every nonzero
  endomorphism of the unit of `Mod_{Spec K}` is invertible, and its identity is not zero.
- `singleShiftTensorUnitIso`: `𝟙⟦c⟧` is the image of the unit of `Mod_{Spec K}` under "degree
  `0`, then shift by `c`".
- `isIso_of_ne_zero_end_shift_tensorUnit`, `not_isZero_shift_tensorUnit`: every nonzero
  endomorphism of `𝟙⟦c⟧` is invertible, and `𝟙⟦c⟧` is not zero.
- `isGE_shift_tensorUnit`, `isLE_shift_tensorUnit`: `𝟙⟦a⟧` is concentrated in cohomological
  degree `-a`. These two hold for every field `K`.
- `le_neg_of_iso_shift_tensorUnit_of_isGE`, `neg_le_of_iso_shift_tensorUnit_of_isLE`: if
  `P ≅ 𝟙⟦m⟧` lies in degrees `≥ n` (resp. `≤ n`), then `n ≤ -m` (resp. `-m ≤ n`).
- `eq_of_iso_shift_tensorUnit`: `𝟙⟦a⟧ ≅ 𝟙⟦b⟧` only if `a = b`.
- `shiftTensorUnitTensorIso`: `𝟙⟦a⟧ ⊗ 𝟙⟦b⟧ ≅ 𝟙⟦a + b⟧`.
- `monoidalPreadditive_derivedCategory_point`: the derived tensor product of `Mod_{Spec K}` is
  additive in each variable. This holds for every field `K`.

Main results, for `K` separably closed of prime characteristic different from `ℓ`:

- `exists_iso_shift_tensorUnit_of_tensor_iso`: if `P` and `P'` are bounded constructible and
  `P ⊗ P' ≅ 𝟙⟦c⟧`, there are integers `m`, `m'` with `m + m' = c`, `P ≅ 𝟙⟦m⟧` and `P' ≅ 𝟙⟦m'⟧`.
- `nonempty_iso_singleFunctor_regular_of_tensor_iso_tensorUnit`: if `P` and `P'` are bounded
  constructible, their cohomology objects `H^i` vanish for `i < 0`, and `P ⊗ P' ≅ 𝟙`, then `P`
  and `P'` are both isomorphic to the regular module `Mod.regular` placed in degree `0`.

## Proofs

**The abstract lemma.** Write `P = ⨁ᵢ E⟦aᵢ⟧` and `P' = ⨁ⱼ E⟦bⱼ⟧`, with inclusions and
projections `inclᵢ`, `projᵢ`, `incl'ⱼ`, `proj'ⱼ`, and let `e : P ⊗ P' ≅ L`. For a pair `x = (i, j)`
put

`p x = e⁻¹ ≫ (projᵢ ⊗ proj'ⱼ) ≫ (inclᵢ ⊗ incl'ⱼ) ≫ e : L ⟶ L`.

- `p x ≠ 0`: the identity of `E⟦aᵢ⟧ ⊗ E⟦bⱼ⟧` factors through `p x`, because
  `(inclᵢ ⊗ incl'ⱼ) ≫ (projᵢ ⊗ proj'ⱼ) = 𝟙`; so `p x = 0` would make `E⟦aᵢ⟧ ⊗ E⟦bⱼ⟧` zero.
- `p x ≫ p y = 0` for `x ≠ y`: the middle composite `(inclᵢ ⊗ incl'ⱼ) ≫ (projᵢ' ⊗ proj'ⱼ')` is
  `(inclᵢ ≫ projᵢ') ⊗ (incl'ⱼ ≫ proj'ⱼ')`, and one of the two factors is zero; a tensor product
  of morphisms with a zero factor is zero since the tensor product is additive.
- So the index type of pairs has at most one element: for `x ≠ y`, `p x` is invertible, and
  `p x ≫ p y = 0` would give `p y = 0`.
- Neither index type is empty: if one were, the identity of `P` (or `P'`), which is the sum of
  the `projᵢ ≫ inclᵢ`, would be zero, so `P ⊗ P'` and hence `L` would be zero.

Hence each index type has exactly one element, and `isoOfUnique` gives the two isomorphisms.

**Endomorphisms of the unit.** The ring equivalence
`AlgebraicGeometry.ProEtale.CondensedRing.endTensorUnitRingEquiv` identifies the endomorphisms
of the unit of `Mod_{Spec K}` with the field `ℚ̄_ℓ`; a nonzero element of a ring isomorphic to a
field is invertible, and such a ring is nontrivial. The functor "degree `0`, then shift by `c`"
from `Mod_{Spec K}` to its derived category is fully faithful and sends the unit to `𝟙⟦c⟧`
(`DerivedCategory.singleFunctorObjUnitIso`), so both properties pass to `𝟙⟦c⟧`
(`CategoryTheory.Functor.isIso_of_ne_zero_end`, `CategoryTheory.Functor.one_ne_zero_end`).

**Degrees.** The unit of the derived category is the unit of `Mod_{Spec K}` in degree `0`, so
it lies in degrees `≥ 0` and `≤ 0` for the standard t-structure, and `𝟙⟦a⟧` lies in degrees
`≥ -a` and `≤ -a`. An object in degrees `≤ -m` and `≥ n` with `-m < n` is zero; as `𝟙⟦m⟧` is
not zero, an object isomorphic to `𝟙⟦m⟧` in degrees `≥ n` has `n ≤ -m`, and symmetrically. Two
isomorphic shifts `𝟙⟦a⟧ ≅ 𝟙⟦b⟧` therefore satisfy `-a ≤ -b` and `-b ≤ -a`.

**Tensor products of shifts.** `shiftTensorUnitTensorIso` is
`DerivedCategory.shiftTensorShiftIso`, `X⟦a⟧ ⊗ Y⟦b⟧ ≅ (X ⊗ Y)⟦a + b⟧`, followed by the shift of
the left unitor `𝟙 ⊗ 𝟙 ≅ 𝟙`.

**Additivity.** `monoidalPreadditive_derivedCategory_point` is the instance
`DerivedCategory.monoidalPreadditive`. It is stated as a theorem in a section where two
high-priority instances naming the derived monoidal structure are switched off, since with them
instance search does not find it; the main theorem passes it explicitly to the abstract lemma.

**Main theorem.** By
`AlgebraicGeometry.ProEtale.CondensedRing.nonempty_shiftDecomposition_of_boundedConstructible`,
`P` and `P'` are finite direct sums of shifts of `𝟙`. The abstract lemma applies with `E = 𝟙`
and `L = 𝟙⟦c⟧`: `L` is not zero and its nonzero endomorphisms are invertible, and
`𝟙⟦a⟧ ⊗ 𝟙⟦b⟧ ≅ 𝟙⟦a + b⟧` is not zero. It gives `P ≅ 𝟙⟦m⟧` and `P' ≅ 𝟙⟦m'⟧`. Then
`𝟙⟦m + m'⟧ ≅ 𝟙⟦m⟧ ⊗ 𝟙⟦m'⟧ ≅ P ⊗ P' ≅ 𝟙⟦c⟧`, so `m + m' = c`.

**Corollary.** Apply the main theorem with `c = 0`, using `𝟙 ≅ 𝟙⟦0⟧`. Vanishing of `H^i` for
`i < 0` says that `P` and `P'` lie in degrees `≥ 0` (`DerivedCategory.isGE_iff`), so `0 ≤ -m` and
`0 ≤ -m'`; with `m + m' = 0` this forces `m = m' = 0`. Finally `𝟙⟦0⟧ ≅ 𝟙`, and `𝟙` is the unit
of `Mod_{Spec K}` in degree `0`, which is the regular module.
