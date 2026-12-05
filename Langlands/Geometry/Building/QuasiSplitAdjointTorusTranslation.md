# Translations of a quasi-split apartment by the adjoint torus

Source: Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`:
the valuation homomorphism of tori in §2.5(b), printed pp. 87–88
(PDF pp. 118–119), the normalization `ω(k×) = ℤ` of Chapter 6, printed
p. 195 (PDF p. 226), Proposition 6.1.22, Remark 6.1.23 and
Lemma 6.1.26(1), printed pp. 208–209 (PDF pp. 239–240), Lemma 6.4.10,
printed pp. 227–228 (PDF pp. 258–259), and Proposition 7.11.4(3),
printed pp. 279–280 (PDF pp. 310–311). Two passages of the 1 November
2024 corrections, `kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`,
are used:

- the correction to §2.5(b), p. 24, defines the valuation homomorphism
  of a torus by `ω_T(t) = (χ ↦ ω(χ(t)))`;
- the correction to Chapter 6, p. 32, replaces the first two sentences
  of the third paragraph of §6.1(c): the apartment of `G` is built from
  valuations of the root datum of the adjoint group `G_ad` and its
  maximal split torus `S_ad`. This is why the translations in
  Proposition 6.1.22 come from the adjoint torus `T_ad`.

## The mathematical condition

Let `G` be quasi-split over `k` with maximal split torus `S`, and let
`T = Z_G(S)`, a maximal torus. Let `T_ad` be the image of `T` in `G_ad`.
Proposition 6.1.22 says that two Chevalley valuations differ by a
translation `v ∈ ω(T_ad(k))`, and that every such translate of a
Chevalley valuation is a Chevalley valuation. Here `ω` is the valuation
homomorphism (2.5.1) of `T_ad`, and its image lies in `V(S_ad)`, which
is the quotient of `V(S)` by the common kernel of the relative roots. A
translation of a valuation of the root datum depends only on the values
`a(v)` of the relative roots. Condition (3) of Proposition 7.11.4 asks
that a point `o + v` of the apartment have `v ∈ ω(T_ad(k))`, where `o`
is a Chevalley valuation.

The character lattice of `T_ad` is the root lattice. A `k`-pinning
`(T, B, {X_a})` gives a basis of it, the set `Δ` of simple roots of
`(G, T, B)`. So a point of `T_ad(K)` over a splitting field `K` is the
same as a family `c : Δ → Kˣ`, namely the values `a(t)` for `a ∈ Δ`.
When `K/k` is Galois, a point of `T_ad(K)` is rational over `k` exactly
when it is fixed by `Aut_k(K)`. The Galois group acts on the characters
by `(σχ)(t) = σ(χ(t))` on rational points `t`, and it acts on `Δ`
because `B` is defined over `k`. So the rational points are the
families with `c(σa) = σ(c(a))` for all `σ` and `a ∈ Δ`.

By the correction to §2.5(b), the valuation homomorphism of `T_ad`
sends the point `t` given by `c` to the element `ω(t)` of `V(S_ad)`
with `a(ω(t)) = ω(c(a))` for each simple root `a`. Here `ω(c(a))` is
the value of `c(a)` for the unique prolongation of the valuation of `k`
to `K`. It does not depend on the choice of `a` in its Galois orbit,
because the prolongation is Galois-invariant. Each relative simple root
is the restriction to `S` of the simple roots in one Galois orbit, and
the relative simple roots form a basis of `X^*(S_ad) ⊗ ℝ`. So the class
of `v ∈ V(S)` in `V(S_ad)` lies in `ω(T_ad(k))` exactly when some
rational family `c` has `a(v) = ω(c(a))` for every `a ∈ Δ`.

Lemma 6.1.26(1) says that `t` acts on the apartment by
`tφ = φ - ω(t)`, so the displacement of a point under the action of `t`
has root values `a(-ω(t)) = -ω(c(a))`. The inverse family `c⁻¹` is
again rational and has the negated values, so the set of displacements
`-ω(t)` and the image `ω(T_ad(k))` are the same subgroup of `V(S_ad)`.
Either description can therefore be used in the condition of
Proposition 6.1.22.

Lemma 6.4.10 computes this group under the normalization `ω(k×) = ℤ`
of Chapter 6: it consists of the `v` with `a(v) ∈ e_a⁻¹ ℤ` for every
simple relative root `a`, where `e_a` is the ramification index of the
field of definition of a lift of `a`. That computation is not part of
this module.

## The Lean definition

The setting is building data `B : IntegerValuationBuildingData v G`
for a group `G` over a field `k` with an integer valuation `v` whose
valuation ring is Henselian (`hH`). The apartment `B.Apartment` belongs
to the maximal split torus `B.S`. It is an affine space over
`TranslationSpace B.i` (module `KPApartment`), the quotient of the real
cocharacters `V B.S` by the common kernel of the relative roots. For
example, for split `GL₂` with its diagonal torus the scalar direction
`(1, 1)` lies in this kernel, so the apartment is one-dimensional. The
input `w : V B.S` of the definition is a representative of its
translation class in `TranslationSpace B.i`. The condition depends only
on the values of the relative roots at `w`, so it depends only on this
class. The class corresponds to an element of `V(S_ad)`, and the
condition says that this element lies in `ω(T_ad(k))`. The valuation `v` takes integer values, and
the predicate keeps the scale of this supplied valuation.

A `k`-pinning of `G` with torus `T` is given, as in
`QuasiSplitChevalleyApartment`, by the structure
`GaloisCompatiblePinningData` of `QuasiSplitCompatiblePinning`: a
`P : GaloisCompatiblePinningData k K G` over a finite Galois extension
`K/k`, with `hj : (torusCentralizer B.i).IsRepresentedBy P.inclusion`.
The simple roots of the pinning are `P.pinning.base.support`, and the
Galois group acts on them by `P.action`. The field `action_root` of
`GaloisCompatiblePinningData` says that this action is the action of
`characterLattice.galoisRepresentation` on the corresponding characters
of the descended torus `P.torus`. The theorem
`characterValue_galoisRepresentation_rationalBaseChangePoint` in
`RootOrbitCharacterAction` states the formula `(σχ)(t) = σ(χ(t))` on
rational points.

`IntegerValuationBuildingData.IsAdjointTorusTranslation hH B P hj w`
holds for `w : V B.S` when there is a family
`c : P.pinning.base.support → Kˣ` such that:

- `c (P.action σ a) = σ (c a)` for every `σ : K ≃ₐ[k] K` and every
  simple root `a`;
- for every simple root `a` and every character `χ` of `B.S` whose base
  change to `K` is the restriction of `a` to `B.S`, the value
  `eval B.S χ w` equals
  `henselianSeparableAddValuation v hH K (c a)`.

The restriction of `a` to `B.S` is the composite of the base change of
`torusCentralizerFactor B.i hj` with the character
`characterLattice.congr P.torusIso (P.pinning.rootDatum.root a)` of the
torus of `P` over `K`. Because `B.S` is split, this restriction is the
base change of exactly one character of `B.S`, so the second clause
fixes the value of the relative root `a|_S` at `w`.

`henselianSeparableAddValuation` (in
`HenselianSeparableIntegerAddValuation`) is the prolongation of the
additive valuation `-log v` to separable extensions of `k`. It takes
the same value on all embeddings and is invariant under automorphisms
(`henselianSeparableAddValuation_algHom`,
`henselianSeparableAddValuation_invariant`). The values `c a` are units,
so their values are finite real numbers.

The second clause is the corrected formula `a(ω(t)) = ω(c(a))`, so
the definition says that the class of `w` in `V(S_ad)` is `ω(t)` for a
rational point `t` of `T_ad`. As explained above, this is the same
subgroup as the set of displacements `-ω(t)` of Lemma 6.1.26(1). The
definition uses the pinning only through its torus, its simple roots
and their Galois action.

The definition uses no adjoint group scheme. The modules
`AdjointTranslation` and `AdjointApartment` work with a supplied
adjoint quotient and its torus square `IsAdjointSplitTorusImage q i j p`.
Here `T_ad(k)` is described through its character lattice instead, which
needs only the pinning.

This module contains only the definition. It proves nothing about it.
In particular, it does not prove Proposition 6.1.22 or Lemma 6.4.10.
