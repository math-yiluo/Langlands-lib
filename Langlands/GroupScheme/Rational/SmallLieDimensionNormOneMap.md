# A norm-one torus in anisotropic groups of small dimension isotropic over a quintic extension

Module: `Langlands.GroupScheme.Rational.SmallLieDimensionNormOneMap`
(namespace `Langlands.GroupScheme`).

The module states and proves `SmallLieDimensionNormOneMapStatement` (theorem
`smallLieDimensionNormOneMap`). Its main intermediate result is the rank bound
`TitsIndexData.card_vertex_le_four_of_dimension_le`.

## The statement

```lean
def SmallLieDimensionNormOneMapStatement : Prop :=
  ∀ (F L : Type u) [Field F] [Infinite F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [IsGalois F L], Module.finrank F L = 5 → HasNoExtensionOfDegreeAtMostFour F →
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom D.X.hom]
      [LocallyOfFiniteType D.X.hom], IsAbsolutelyAlmostSimple D → IsAnisotropic D →
      Lie.dimension D ≤ 25 →
      ¬ IsAnisotropic ((GroupScheme.baseChange (algebraBaseMap F L)).obj D) →
        ∃ n : (WeilGm.normOneCommGroupScheme (CommRingCat.of F) L).toGrp ⟶ D,
          IsFinite n.hom.hom.left
```

* `F` is an infinite field and `L / F` is a Galois extension of degree `5`.
* `HasNoExtensionOfDegreeAtMostFour F` (module
  `Langlands.GroupScheme.Rational.SmallAnisotropicInnerTypeA`) says that every finite field
  extension of `F` of degree at most `4` has degree `1`.
* `D` is an affine group scheme locally of finite type over `F` which is absolutely almost
  simple (`IsAbsolutelyAlmostSimple`: almost simple over `F` and over the algebraic closure
  of `F`) and anisotropic (`IsAnisotropic`: split rank zero over `F`).
* `Lie.dimension D ≤ 25`: the Lie algebra of `D` (the kernel of `D(F[ε]) → D(F)`) has
  dimension at most `25` over `F`.
* The base change `D_L` is not anisotropic.
* The conclusion is a homomorphism of group schemes from the norm-one torus
  `R^1_{L/F} 𝔾_m` (`WeilGm.normOneCommGroupScheme (CommRingCat.of F) L`) to `D` whose
  underlying morphism of schemes is finite.

`D` is not assumed simply connected, so the homomorphism is in general not a closed
immersion: it is a maximal torus of the simply connected cover of `D` followed by the
covering map.

## Other declarations

* `TitsIndexData.nonempty_vertex_of_hasIrreducibleCartanType`: Tits index data `d` with
  `d.HasIrreducibleCartanType` have at least one absolute simple root.
* `TitsIndexData.exists_path_of_numbering`: if the Cartan matrix of `d` is a matrix `M`
  in a numbering of the absolute simple roots by `Fin n`, then four distinct indices
  `w 0, …, w 3` with `M (w (l+1)) (w l) ≠ 0` for `l = 0, 1, 2` give four distinct absolute
  simple roots with the same property for `d.cartan`.
* `TitsIndexData.exists_path_of_hasIrreducibleCartanType`: if `d.HasIrreducibleCartanType`
  and `d` has at least five absolute simple roots, then four distinct absolute simple
  roots `v 0, …, v 3` satisfy `d.cartan (v (l+1)) (v l) ≠ 0` for `l = 0, 1, 2`.
* `TitsIndexData.card_vertex_le_four_of_dimension_le`: if `G` is absolutely almost simple
  with `Lie.dimension G ≤ 25`, then every Tits index data `d` of `G` has at most four
  absolute simple roots (`Nat.card d.Vertex ≤ 4`).

## Mathematical origin

The statement is an auxiliary result of the formalization, not taken from a source in this
form. It is a step of Section 6.8 of Platonov–Rapinchuk, *Algebraic Groups and Number
Theory* (printed pp. 393–394), in the proof of Chernousov's theorem for `E₈`. There `E` is
the maximal solvable extension of a number field whose degree involves only the primes `2`
and `3`, so `E` has no extensions of degree at most `4`, `L / E` is cyclic of degree `5`,
and `G` is an `E`-anisotropic form of `E₈` split by `L`. By Theorem 6.30 of the book, `G`
has a proper semisimple subgroup `H` defined over `E` and isotropic over `L`, which may be
taken `E`-simple, so `H` is isogenous to a restriction of scalars `R_{P/E}` of an
absolutely simple group. The book then uses the cases of its Theorem 6.29 already proved
and the absence of extensions of `E` of degree at most `4` to conclude that `P = E` and
that `H` is an inner form of type `A₄`, namely the norm-one group of a division algebra of
degree `5` split by `L`, in which `L` embeds as a maximal subfield; this gives the
norm-one torus of `L / E` in `H`.

The statement of this module is that step for a group `D` which is already absolutely
almost simple (the case `P = E`), over an arbitrary infinite field without extensions of
degree `2`, `3` or `4`. The hypothesis `Lie.dimension D ≤ 25` is not in the book. It
replaces the book's appeal to the earlier cases of Theorem 6.29: a group of dimension at
most `25` has at most four absolute simple roots (step 2 of the proof below), and an
anisotropic group with at most four absolute simple roots over such a field is an inner
form of type `A₄` (`TitsIndexData.hasInnerTypeA_four_of_card_le_four`). The rank bound is
the standard dimension count `dim = rank + number of roots`; the bound `25` is not sharp
for it (the proof gives the same conclusion for dimension at most `26`), and it admits the
groups of type `A₄`, of dimension `24`.

## Proof

1. *A path in the Dynkin diagram*
   (`TitsIndexData.exists_path_of_hasIrreducibleCartanType`). In each of the numbered
   Cartan matrices of `HasIrreducibleCartanType` with at least five vertices, four
   vertices form a path: the vertices `0, 1, 2, 3` in `CartanMatrix.A n`, `B n`, `C n` and
   `D n` for `n ≥ 5`, where consecutive indices have a nonzero entry, and the vertices
   `0, 2, 3, 4` in `CartanMatrix.E 6`, `E 7` and `E 8`, checked by `decide`. The matrices
   `F₄` and `G₂` have fewer than five vertices.

2. *The rank bound* (`TitsIndexData.card_vertex_le_four_of_dimension_le`). Suppose `d` has
   `r ≥ 5` absolute simple roots. Since `G` is absolutely almost simple, `d` has
   irreducible Cartan type (`absolutelyAlmostSimpleCartanClassification`), so step 1 gives
   a path of four absolute simple roots. Distinct simple roots of the pinning of `d` over
   the separable closure pair nonpositively, because the matrix of their pairings is a
   Cartan matrix of finite type (`IsRootDatumOf.pairing_isFiniteCartan`). Hence the
   absolute root datum has at least `2 (r + 6)` roots
   (`Langlands.LinearAlgebra.PathRootCount.two_mul_card_support_add_six_le`). The Lie
   algebra of the base change of `G` to the separable closure has dimension equal to the
   dimension of the maximal torus of the pinning plus the number of roots
   (`IsRootDatumOf.finrank_lie_eq_torus_add_card`), the torus has dimension at least `r`
   (`SplitPinning.card_base_le_torusDimension`), and the Lie dimension is unchanged by the
   field extension (`Lie.dimension_fieldExtension`). So
   `Lie.dimension G ≥ r + 2 (r + 6) ≥ 27`, contradicting `Lie.dimension G ≤ 25`.

3. *The simply connected cover.* `D` is semisimple, so it has a simply connected cover
   `π : C ⟶ D` (`simplyConnectedCoverExistence`), a central isogeny. The split rank is
   invariant under central isogenies (`IsCentralIsogeny.splitRank_eq`), and central
   isogenies are stable under base change (`IsCentralIsogeny.baseChange`), so `C` is
   anisotropic and `C_L` is not. `C` is almost simple over `F`, and its base change to the
   algebraic closure is almost simple, by `IsAlmostSimple.of_isCentralIsogeny` applied to
   `π` and to its base change; the base change of `C` is smooth and connected because it
   is simply connected (`isSimplyConnectedFieldExtension`). So `C` is absolutely almost
   simple. An isogeny of smooth groups preserves the Lie dimension
   (`Lie.finrank_kernel_eq_of_isogeny`), so `Lie.dimension C ≤ 25`.

4. *Inner type `A₄`.* Choose Tits index data `d` of `C` (`titsIndexExistence`). By step 2
   it has at most four absolute simple roots, and it has at least one
   (`TitsIndexData.nonempty_vertex_of_hasIrreducibleCartanType`). Since `C` is anisotropic
   and `F` has no extensions of degree at most `4`,
   `TitsIndexData.hasInnerTypeA_four_of_card_le_four` gives `d.HasInnerTypeA 4`.

5. *The norm-one torus.* The theorem
   `exists_maximalNormOneTorus_of_anisotropic_innerTypeA_prime` of the module
   `Langlands.GroupScheme.Rational.PrimeDegreeNormOneIsotropy`, for the prime `5`, applies
   to the anisotropic simply connected group `C` of inner type `A₄` which becomes
   isotropic over the Galois extension `L` of degree `5`, and gives a maximal torus
   `i : R^1_{L/F} 𝔾_m ⟶ C`. A maximal torus is a closed immersion, and the central isogeny
   `π` is finite (`IsCentralIsogeny.isFinite`), so the composite `i ≫ π` is finite.
