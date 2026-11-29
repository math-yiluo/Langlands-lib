# Small anisotropic groups over fields without extensions of degree at most four

Module: `Langlands.GroupScheme.Rational.SmallAnisotropicInnerTypeA`
(namespace `Langlands.GroupScheme`).

The module states and proves `SmallAnisotropicInnerTypeAStatement` (theorem
`smallAnisotropicInnerTypeA`, through `TitsIndexData.hasInnerTypeA_four_of_card_le_four`):
over a field without extensions of degree `2`, `3` or `4`, an anisotropic semisimple group
with at least one absolute root and at most four absolute simple roots is an inner form of
type `A₄`.

## The statement

```lean
def HasNoExtensionOfDegreeAtMostFour (F : Type u) [Field F] : Prop :=
  ∀ (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E],
    Module.finrank F E ≤ 4 → Module.finrank F E = 1

def SmallAnisotropicInnerTypeAStatement : Prop :=
  ∀ (K : Type u) [Field K] (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G),
    HasNoExtensionOfDegreeAtMostFour K → IsAnisotropic G → Nonempty d.pinning.rootIndex →
      Nat.card d.Vertex ≤ 4 → d.HasInnerTypeA 4
```

* `HasNoExtensionOfDegreeAtMostFour F` says that every finite field extension of `F` of
  degree at most `4` (in the universe of `F`) has degree `1`: the field `F` has no
  extension of degree `2`, `3` or `4`. Separability is not required of the extension.
* `G` is an affine group scheme locally of finite type over `K` with Tits index data `d`
  (`TitsIndexData G`, which contains that `G` is semisimple, a maximal torus of `G` split
  over the separable closure `K^sep` with its root datum `d.pinning.rootDatum` and a base
  of it, and a maximal split torus of `G`).
* `IsAnisotropic G` says that the split rank of `G` over `K` is zero.
* `d.pinning.rootIndex` is the index type of the absolute roots, the roots of the maximal
  torus over `K^sep`; its nonemptiness says that `G` has at least one absolute root.
* `d.Vertex` is the type of the absolute simple roots (the support of the base of the
  absolute root datum); the hypothesis says there are at most four of them.
* `d.HasInnerTypeA 4` says that the simple roots can be numbered by `Fin 4` so that the
  Cartan matrix `d.cartan` of pairings of simple roots with simple coroots is
  `CartanMatrix.A 4`, and that the star action `d.star` of the absolute Galois group of `K`
  fixes every simple root.

No simplicity hypothesis is made: the conclusion contains that the Dynkin diagram of `G`
is connected.

## Mathematical origin

The statement is an auxiliary result of the formalization, not taken from a source in this
form. It is the group-theoretic content of a step of Section 6.8 of Platonov–Rapinchuk,
*Algebraic Groups and Number Theory* (printed p. 393), in the proof of Chernousov's theorem
for `E₈`: there `E` is the maximal solvable extension of a number field whose degree
involves only the primes `2` and `3`, so `E` has no extensions of degree at most `4`, and
the book concludes from the classification of simple groups over number fields that an
`E`-anisotropic simple group of small rank is an inner form of type `A₄`. The module proves
the conclusion over an arbitrary field without extensions of degree at most `4`, from the
action of the Galois group on the absolute root datum, with no arithmetic input.

## Proof

Write `Γ = Gal(K^sep/K)`, let `P = d.pinning.rootDatum` be the absolute root datum with its
base `b`, and let `ρ = d.pinning.galoisAction : Γ →* P.Aut` be the action of `Γ` on `P`.

1. *The Cartan matrix is of finite type* (`IsRootDatumOf.pairing_isFiniteCartan`). For the
   root datum `P` of a split torus in a group, with base `b`, the matrix of the pairings
   `P.pairing u v` for `u, v` in the support of `b` satisfies `Matrix.IsFiniteCartan`. The
   Library transports `P` and `b` to a rational root system with a base
   (`IsRootDatumOf.rationalBase`, `rationalBaseSupportEquiv`,
   `cartanMatrix_rationalBaseSupportEquiv`) whose Cartan matrix has the same entries, and
   Mathlib's `RootPairing.Base.cartanMatrix_isFiniteCartan` applies to it. It is used for
   the base change of `G` to `K^sep` and the maximal torus of the pinning.

2. *The image of `Γ` has no proper subgroup of finite index at most four.* The kernel of
   `ρ` is open (`TitsIndexData.galoisAction_ker_isOpen`): by `starActionContinuity` the
   action is trivial on the fixing subgroup of a finite subextension. A subgroup `H` of `Γ`
   containing the kernel, of finite index at most `4`, is therefore open, hence closed, and
   by the Galois correspondence for infinite Galois extensions
   (`InfiniteGalois.fixingSubgroup_fixedField`,
   `IntermediateField.finrank_eq_fixingSubgroup_index`) its fixed field is an extension of
   `K` of degree the index of `H`. The hypothesis on `K` makes this degree `1`, so `H = Γ`
   (`TitsIndexData.eq_top_of_index_le_four`). Taking preimages under `Γ → ρ(Γ)` gives the
   same for the subgroups of the image `ρ(Γ)`
   (`TitsIndexData.range_galoisAction_eq_top_of_index_le_four`).

3. *Dichotomy.* The theorem `Langlands.LinearAlgebra.SmallRootDatum.index_fixed_or_typeA`
   of the module `Langlands.LinearAlgebra.SmallRootDatumGaloisTrivial`, applied to `P`,
   `b` and the inclusion of `ρ(Γ)` in `P.Aut`, uses steps 1 and 2 and the bound on the
   number of simple roots to give: either every element of `ρ(Γ)` fixes every root, or the
   Cartan matrix is of type `A₄`.

4. *The first alternative is impossible*
   (`TitsIndexData.isEmpty_rootIndex_of_galoisAction_fixed`). If `Γ` fixes every root,
   then each root is a character of the maximal torus fixed by `Γ`, and
   `IsAnisotropic.galoisFixed_character_eq_zero` shows that a Galois-fixed character of a
   maximal torus of an anisotropic group is zero. A root is not zero, so there would be no
   roots, against the hypothesis.

5. *The star action is trivial.* In the second alternative, if the star action were not
   trivial, then by `TitsIndexData.starImagePair_of_A` its image would be of order two and
   by `StarImagePair.finrank_starField` the fixed field `d.starField` of its kernel would
   be an extension of `K` of degree `2`, which `K` does not have.
