# A norm-one torus in small anisotropic groups split by a quintic extension

Module: `Langlands.GroupScheme.Rational.SmallSplitRankNormOneMap`
(namespace `Langlands.GroupScheme`).

The module states and proves `SmallSplitRankNormOneMapStatement` (theorem
`smallSplitRankNormOneMap`, through `exists_maximalNormOneTorus_of_splitRank_le_four`).

## The statement

```lean
def SmallSplitRankNormOneMapStatement : Prop :=
  ∀ (F L : Type u) [Field F] [Infinite F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L], Module.finrank F L = 5 → HasNoExtensionOfDegreeAtMostFour F →
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))), IsSimplyConnected D → IsAnisotropic D →
      HasSplitMaximalTorus ((GroupScheme.baseChange (algebraBaseMap F L)).obj D) →
      splitRank ((GroupScheme.baseChange (algebraBaseMap F L)).obj D) ≤ 4 →
      HasNontrivialPoints D →
        ∃ n : (WeilGm.normOneCommGroupScheme (CommRingCat.of F) L).toGrp ⟶ D,
          IsFinite n.hom.hom.left
```

* `F` is an infinite field and `L / F` is a Galois extension of degree `5`.
* `HasNoExtensionOfDegreeAtMostFour F` (module
  `Langlands.GroupScheme.Rational.SmallAnisotropicInnerTypeA`) says that every finite field
  extension of `F` of degree at most `4` has degree `1`.
* `D` is a group scheme over `F` which is simply connected (`IsSimplyConnected`, which
  includes semisimple) and anisotropic (`IsAnisotropic`: split rank zero over `F`).
* The base change `D_L` has a split maximal torus (`HasSplitMaximalTorus`) and split rank
  at most `4`.
* `HasNontrivialPoints D` says that `D` has a point different from the identity over some
  scheme over `F`, that is, `D` is not the trivial group.
* The conclusion is a homomorphism of group schemes from the norm-one torus
  `R^1_{L/F} 𝔾_m` (`WeilGm.normOneCommGroupScheme (CommRingCat.of F) L`) to `D` whose
  underlying morphism of schemes is finite.

The theorem `exists_maximalNormOneTorus_of_splitRank_le_four` proves, under the same
hypotheses, the stronger conclusion that the homomorphism can be chosen to be a maximal
torus of `D` (`IsMaximalTorus`), in particular a closed immersion.

## Mathematical origin

The statement is an auxiliary result of the formalization, not taken from a source in this
form. It is a step of Section 6.8 of Platonov–Rapinchuk, *Algebraic Groups and Number
Theory* (printed pp. 393–394), in the proof of Chernousov's theorem for `E₈`. There `E` is
the maximal solvable extension of a number field whose degree involves only the primes `2`
and `3`, so `E` has no extensions of degree `2`, `3` or `4`, and `L / E` is cyclic of
degree `5`. The book first obtains the norm-one torus of `L / E` from an `E`-anisotropic
subgroup of inner type `A₄` split by `L`: such a group is the norm-one group of a division
algebra of degree `5` split by `L`, in which `L` embeds as a maximal subfield. It then
treats the derived group of the centralizer of this torus in two cases (printed p. 394):
the case in which it is trivial, and the case in which it is nontrivial, where the same
construction is repeated and gives a second norm-one torus. The statement of this module
is the construction in the nontrivial case: the hypothesis `HasNontrivialPoints D` is that
case's assumption, and it cannot be dropped, since the trivial group satisfies all the
other hypotheses (it has split rank zero over `F` and over `L`) and receives no finite map
from the four-dimensional norm-one torus. The module proves the maximal-torus and
finite-map conclusions under the displayed hypotheses, over an arbitrary infinite field
without extensions of degree `2`, `3` or `4`.

## Proof

1. *`D_L` is isotropic*
   (`not_isAnisotropic_of_hasSplitMaximalTorus_of_hasNontrivialPoints`). A connected
   reductive group `G` with a split maximal torus `t : T ⟶ G` and a nonidentity point is
   isotropic. If `G` were anisotropic, its split subtorus `T` would have no roots
   (`IsAnisotropic.roots_eq_empty`), so `t` would be an isomorphism
   (`IsConnectedReductive.isIso_of_roots_eq_empty`), and `T` would be a split torus on an
   empty index type (`IsAnisotropic.isEmpty_of_isSplitSubtorus`), all of whose points are
   the identity (`splitTorus.pointsEquiv`). This is applied to `D_L`, which is simply
   connected (`isSimplyConnectedFieldExtension`) and has a nonidentity point because `D`
   has one (`hasNontrivialPoints_baseChange_iff`).

2. *The split rank of `D_L` is the number of absolute simple roots of `D`.* Choose a
   split pinning `p` of `D_L` for the given split maximal torus (`splitPinningExistence`)
   and Tits index data `d` of `D` (`titsIndexExistence`). The split rank of `D_L` is the
   dimension of the split maximal torus
   (`splitRank_eq_torusDimension_of_split_maximalTorus`, from the second part of
   `maximalSplitTorusConjugacy`), which for a simply connected group is the number of
   simple roots of `p` (`SplitPinning.torusDimension_eq_card_base_of_isSimplyConnected`);
   together these give `SplitPinning.splitRank_eq_card_base`. The simple roots of `p`
   correspond bijectively to the absolute simple roots `d.Vertex`
   (`TitsIndexData.nonempty_base_support_equiv_vertex`): embed `L` in the separable closure
   `F^sep`, base change `p` to `F^sep` (`SplitPinning.baseChange`,
   `SplitPinning.baseChangeSimpleEquiv`), and compare it with the pinning of `d` through
   the isomorphism `(D_L)_{F^sep} ≅ D_{F^sep}` (`GaloisPointComparison.towerBaseChangeIso`,
   `SplitPinning.exists_rootDatumEquiv_base_of_iso`).

3. *Inner type `A₄`.* By steps 1 and 2 the number of absolute simple roots of `D` is at
   least `1` and at most `4`. Since `D` is anisotropic and `F` has no extensions of degree
   at most `4`, `TitsIndexData.hasInnerTypeA_four_of_card_le_four` gives
   `d.HasInnerTypeA 4`.

4. *The norm-one torus.* The theorem
   `exists_maximalNormOneTorus_of_anisotropic_innerTypeA_prime` of the module
   `Langlands.GroupScheme.Rational.PrimeDegreeNormOneIsotropy`, for the prime `5`, applies
   to the anisotropic simply connected group `D` of inner type `A₄` which becomes isotropic
   over the Galois extension `L` of degree `5` (step 1), and gives a maximal torus
   `R^1_{L/F} 𝔾_m ⟶ D`. A maximal torus is a closed immersion, hence finite.
