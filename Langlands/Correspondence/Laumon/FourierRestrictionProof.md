# Restriction of the arithmetic Fourier transform: proof

Module `Langlands.Correspondence.Laumon.FourierRestrictionProof`. The theorem
`Langlands.Henniart.Laumon.arithmeticFourierRestriction` proves
`Langlands.Henniart.Laumon.ArithmeticFourierRestrictionStatement` (module
`Langlands.Correspondence.Laumon.FourierRealization`) at its universe parameter `u`.

## The statement

Let `k` be a finite field, `ℓ ≠ char k` a prime and `ψ : k → ℚ̄_ℓ` an additive character, with
`A = 𝔸¹_k` (`fourierLine k`) and `Λ = ℚ̲̄_ℓ` (`Profinite.padicAlgClRingObj ℓ`). The statement
compares `boundedConstructibleArithmeticFourier k ℓ ψ : Dᵇc(A)⟦Λ⟧ ⥤ Dᵇc(A')⟦Λ⟧`, Laumon's
`K ↦ Rpr'_!(pr^*K ⊗ Lψ(xx'))[1]` (Laumon 1987, (1.2.1.1), p. 141), with the ambient transform
`ambientArithmeticFourier k ℓ ψ` on the whole derived category of `Λ`-modules. It asserts:

1. the ambient transform of a bounded constructible complex is bounded constructible;
2. `boundedConstructibleArithmeticFourier k ℓ ψ ⋙ ι ≅ ι ⋙ ambientArithmeticFourier k ℓ ψ`, for `ι`
   the inclusion of bounded constructible complexes;
3. for every open immersion `j : U ↪ A` of separated `k`-schemes of finite type,
   `j_! ⋙ boundedConstructibleArithmeticFourier k ℓ ψ ⋙ ι` is isomorphic to `ι` followed by the
   ambient compact support pushforward `rightDerivedLowerShriekOfCompactification` for
   `Compactification.ofIsOpenImmersion j.left` and by the ambient transform.

## The proof

**The ambient transform unfolded** (`ambientArithmeticFourier_eq`). Unfolding
`condensedFieldFourierTransform`, `condensedAffineFourierTransform` and
`condensedFourierTransform` of weil-conjectures, the ambient transform is the derived pullback
along `pr`, the tensor product with the kernel in degree `0`, the ambient compact support
pushforward for `fourierProjectionCompactification k` and the shift by
`Fintype.card PUnit = 1`. The kernel there is `condensedFourierKernel` for the structure morphism
`pr₁ ≫ π ≫ Spec(algebraMap k k)` of `A × A'` over `Spec k`, while `arithmeticFourierKernel k ℓ ψ`
uses `pr₁ ≫ π`. Since `algebraMap k k = id` and `Spec.map id = 𝟙`, the two structure morphisms
are equal. The lemma `condensedFourierKernel_congr_over` says that the kernel depends on the
structure morphism only through it, which is proved by substituting the equality. So the ambient
transform equals
`L(pr^*) ⋙ tensorRight (arithmeticFourierKernel k ℓ ψ).obj ⋙ Rpr'_!(c) ⋙ [1]`.

**Part (2)** (`boundedConstructibleArithmeticFourierCompatibility`). The bounded constructible
transform is the composite of four bounded constructible operations. Each commutes with `ι`,
by an isomorphism from weil-conjectures or Mathlib. The proof composes these four isomorphisms,
from the last operation to the first:

- the shift: `ι` commutes with `[1]` (`Functor.commShiftIso`);
- the compact support pushforward:
  `boundedConstructibleLowerShriekOfCompactificationCompatibility` for
  `fourierProjectionCompactification k`;
- the tensor product with the kernel: `ι` is a monoidal functor, so
  `Functor.Monoidal.commTensorRight` identifies `tensorRight K₀ ⋙ ι` with
  `ι ⋙ tensorRight (ι K₀)`, here with `K₀` the kernel;
- the pullback: `boundedConstructibleUpperStarCompatibility` along `fourierFirstProjection k`.

Rewriting with `ambientArithmeticFourier_eq` (as `eqToIso`) then gives part (2).

**Part (1).** For a bounded constructible `K`, the component at `K` of the isomorphism of part (2)
identifies the ambient transform of `K` with the inclusion of a bounded constructible complex.
`boundedConstructible` is closed under isomorphism (`ObjectProperty.prop_of_iso`).

**Part (3).** The helper is
`boundedConstructibleOpenImmersionLowerShriekCompactificationCompatibility`. It is stated for
any open immersion `j : U ↪ X` of separated schemes of finite type over a field `k` of prime
characteristic `p ≠ ℓ` (not necessarily finite), and gives `j_! ⋙ ι ≅ ι ⋙ Rj_!(Compactification.ofIsOpenImmersion j.left)`. The
compactification `Compactification.ofIsOpenImmersion j.left` has open part `j` and proper part
the identity of `X`. The bounded constructible compact support pushforward for it,
`boundedConstructibleLowerShriekOfCompactification`, is `j_! ⋙ R(𝟙 X)_*` by definition. So the
helper is the inverse of `boundedConstructibleLowerStarId : R(𝟙 X)_* ≅ 𝟭` whiskered by `j_!`,
followed by `boundedConstructibleLowerShriekOfCompactificationCompatibility`. Part (3) is part
(2) whiskered on the left by `j_!`, followed by the helper whiskered on the right by the ambient
transform.

The page `FourierRealization.md` gives the places in Laumon 1987 that the statement follows. The
proof compares two Lean constructions of the same functor, and that comparison is not taken from
a source.

## Axioms

`#print axioms Langlands.Henniart.Laumon.arithmeticFourierRestriction` lists only `propext`,
`Classical.choice` and `Quot.sound`.

## Imports

The module imports only `Langlands.Correspondence.Laumon.FourierRealization` (the statement). The
weil-conjectures results it uses come through that import:

- `boundedConstructibleLowerShriekOfCompactificationCompatibility`
  (`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleLowerStar`);
- `boundedConstructibleUpperStarCompatibility`
  (`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructible`);
- `boundedConstructibleLowerStarId`
  (`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructiblePullback`).

It imports no Mathlib module directly.
