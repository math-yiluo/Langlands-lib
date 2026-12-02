# Supercuspidal components stable under a twist, at a non-split conjugate pair

The module `Langlands.Automorphic.Unramified.NonsplitTwistStablePair` defines two
propositions about a cuspidal realization over a number field `F`. It also proves
two lemmas: one says when a place has a single place above it, the other gives
the negation of the second proposition as a disjunction. The propositions are
the hypotheses that split the restricted Arthur–Clozel Theorem III.4.2(a)
(`RestrictedCyclicPrimeIsobaricLiftStatement`) into two cases:

- `RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement` assumes the
  negation of `IsNonsplitTwistStablePair`;
- `RestrictedCyclicPrimeIsobaricLiftNonsplitStableStatement` assumes
  `IsNonsplitTwistStablePair`.

The declarations are in the namespace
`Langlands.Automorphic.CuspidalOperatorRealization`, so for a realization `S`
they are written `S.HasTwistStableSupercuspidalComponent` and
`S.IsNonsplitTwistStablePair`. Throughout, `F` is a number field whose additive
adele quotient is compact (`[CompactSpace (AdeleQuotient F)]`). This instance
hypothesis is required by the vocabulary of cuspidal realizations and their
spectral presentations. `S : CuspidalOperatorRealization F r` is a cuspidal
realization of matrix rank `r + 1`.

## Definitions

**`HasTwistStableSupercuspidalComponent η S v`.** Here `η : HeckeCharacter F`
and `v : FinitePlace F`. The proposition says that some spectral presentation
`P : CuspidalSpectralPresentation S` has a local component `S_v = P.localComponent v`
at `v` with two properties:

1. `S_v` is supercuspidal (`LocalRealization.IsSupercuspidal`);
2. `S_v` has the same smooth class as its twist by `η`:
   `(S_v.heckeDeterminantTwist η).isoClass = S_v.isoClass`.

`LocalRealization.heckeDeterminantTwist` (module
`Langlands.Automorphic.HeckeTwist.FiniteLocalTwist`) multiplies the realization
by `η ∘ det`. On the result, `GL_{r+1}(F_v)` acts by
`g ↦ η_v(det g) · S_v(g)`, where `η_v` is the component of `η` at `v`. So the
second condition is `S_v ≅ S_v ⊗ (η_v ∘ det)`.

The universe parameters are `uF` (the universe of `F`) and `uV` (that of the
spectral presentations), as in `IsoClass.HasSupercuspidalComponent`.

**`IsNonsplitTwistStablePair E η S v`.** Here `F` is moreover a CM field
(`[NumberField.IsCMField F]`), so that the complex conjugate place
`Harris.conjPlace F v` is defined. `E` is a number field with
`[Algebra F E]`. The proposition is the conjunction of four conditions:

1. `v` has a single place of `E` above it:
   `∃ w₀ : FinitePlacesAbove E v, ∀ w, w = w₀`;
2. `S.HasTwistStableSupercuspidalComponent η v`;
3. `c(v) = Harris.conjPlace F v` has a single place of `E` above it;
4. `S.HasTwistStableSupercuspidalComponent η (Harris.conjPlace F v)`.

`FinitePlacesAbove E v` is the type of the height-one primes of the ring of
integers of `E` that lie over `v` (module
`Langlands.Global.AdelicFunctoriality.Norm`). The universe parameters are `uF`,
`uE` (the universe of `E`) and `uV`.

When `E/F` is Galois of prime degree `ℓ`, the number of places of `E` above a
finite place of `F` divides `ℓ`, so it is `1` or `ℓ`. Condition 1 then says
that `v` does not split in `E`: it is inert or ramified, and the completion of
`E` at the place above `v` is cyclic of degree `ℓ` over `F_v`. If moreover
`η` has norm kernel `E` (`HeckeCharacter.HasNormKernel`), local class field
theory makes `η_v` a character of order `ℓ` whose kernel is the norm group of
that completion. These facts are not used in the module.

## Lemmas

- `exists_forall_eq_placesAbove_iff E v`: a finite place `v` of `F` has a
  single place of `E` above it exactly when it does not have two distinct
  ones:
  `(∃ w₀ : FinitePlacesAbove E v, ∀ w, w = w₀) ↔ ¬ ∃ w₁ w₂ : FinitePlacesAbove E v, w₁ ≠ w₂`.
  One direction is immediate. For the other, the proof takes a place `w₀`
  above `v`, which exists by the instance `finitePlacesAbove_nonempty`
  (module `Langlands.Global.AdelicFunctoriality.LocalDegree`). Every other
  place above `v` must then equal `w₀`. The instance hypotheses
  `[NumberField F]` and compactness of the adele quotient are omitted from
  this lemma; only `[Field F]` is used.
- `not_isNonsplitTwistStablePair_iff E η S v`: the negation of
  `S.IsNonsplitTwistStablePair E η v` is the disjunction of four alternatives:
  1. `v` has two distinct places of `E` above it;
  2. `¬ S.HasTwistStableSupercuspidalComponent η v`;
  3. `c(v)` has two distinct places of `E` above it;
  4. `¬ S.HasTwistStableSupercuspidalComponent η (Harris.conjPlace F v)`.

  The proof rewrites conditions 1 and 3 by the first lemma and pushes the
  negation through the conjunction.

Alternative 2 says that no spectral presentation of `S` has at `v` a
supercuspidal component isomorphic to its twist by `η_v ∘ det`. Suppose `S` has
a supercuspidal component at `v`, as the statements that use this module
assume. Then alternative 2 says that this component is not isomorphic to its
twist, and the choice of presentation does not matter. Supercuspidal components
are irreducible by definition (`LocalRealization.IsSupercuspidal`), and two
presentations whose components at `v` are irreducible have components in the
same smooth class (`CuspidalSpectralPresentation.localComponent_isoClass_eq`,
module `Langlands.Automorphic.AssociatedPresentationComparison`). Isomorphic
representations have isomorphic twists. The lemma
`not_isNonsplitTwistStablePair_iff` does not use this reading. Alternative 4 at `c(v)` reads in the
same way. In prime degree the negation of the pair condition is therefore: `v`
splits in `E`, or `S_v ≇ S_v ⊗ η_v`, or the same holds at `c(v)`.

## Sources

The case distinction is that of the existence part of Arthur–Clozel, Theorem
III.4.2(a): J. Arthur and L. Clozel, *Simple Algebras, Base Change, and the
Advanced Theory of the Trace Formula*, Annals of Mathematics Studies 120
(1989), registered as `arthur-clozel-1989-base-change` (SHA-256
`c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`). At a place
`v` with a single place `w` above it, the twist-stability of a supercuspidal
component decides the shape of its local base change. Let `π` be an irreducible
supercuspidal representation of `GL_n(F_v)` and `g` the order of its stabilizer
in the group generated by `η_v`; when `E/F` has prime degree `ℓ`, `g` is `1` or
`ℓ`. Let `σ` generate `Gal(E_w/F_v)`. By Henniart–Lemaire II.4.12 (G. Henniart and
B. Lemaire, *Changement de base et induction automorphe pour `GL_n` en
caractéristique non nulle*, Mém. SMF 124 (2011), printed p. 96, registered as
`provided-a0a5445aba86b871bcd83f08813de3234fddb463ff9bb3c9dfd60d2d2fcdae61`; in
the Library, `CuspidalSigmaLiftStructureStatement`), every `σ`-lift of `π` is
`Π₁ × Π₁^σ × ⋯ × Π₁^{σ^{g-1}}` for a supercuspidal `Π₁` of `GL_{n/g}(E_w)`. So
the lift is supercuspidal exactly when `π ⊗ η_v ≇ π`, and properly induced
otherwise. Arthur and Clozel describe the same shape for discrete series in
Proposition I.6.6(i) (printed p. 58), whose proof uses Lemma III.6.6, and Lemma
I.6.10 (printed p. 62). The paired pages of the two statements explain how
this decides what the comparison of simple trace formulas reaches.

The definitions are derived: Arthur and Clozel do not state the case
distinction in this form.
