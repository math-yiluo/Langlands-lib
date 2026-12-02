# Lifting points of the Abel difference map

`Langlands.AbelianScheme.CurveAbelDifferencePointLiftingStatement` states
that for a smooth proper geometrically integral curve `c : C ⟶ Spec k`
and every degree `d` at least its arithmetic genus `g`, the Abel difference
map `α : H ×_k H ⟶ J` lifts every point `j : Spec K ⟶ J` with `K` separably
closed. Here `H` represents `hilbertPresheaf c d` and `J` represents
`picardFunctorDegree c 0`. The point `j` induces the map `Spec K ⟶ Spec k`.
The theorem `curveAbelDifferencePointLifting` proves the proposition in
universe `u`. The theorem `surjective_curveAbelDifferenceMap_of_genus_le`
applies the lift to the separable closure of each residue field of `J`
and evaluates it at the unique point of its spectrum.

## Proof

- `CurveAbelDifferencePointLifting.exists_abelClass_eq_of_genus_le`
  starts with an actual class of degree `d` on `C_K` for any field extension
  `K/k`. Its invertible module `M` has Euler characteristic `d + 1 - g > 0`,
  using `Modules.eulerChar_eq_degree_add` and `Scheme.arithmeticGenus_pullback`.
  Thus `H⁰(C_K,M)` is nonzero. A nonzero section has invertible zero-locus
  ideal because `C_K` is integral. The divisor is finite over `K` and its
  length is the degree of the dual of its ideal, by
  `IdealSheafData.IsInvertible.degree_dual_toModules`. The isomorphism of
  this dual with `M` gives the required Abel class of a degree-`d` Hilbert
  point.
- `CurveAbelDifferencePointLifting.toSheafify_app_surjective_of_isSepClosed`
  transports a degree-zero Picard section at `Spec K` to `Pic⁰_{C_K/K}`
  using `picardFunctorDegreeIsoOfIsPullback`. Over the separably closed
  ground field `K`, `bijective_toSheafify_app_picardSubfunctorDegree_zero`
  lifts the section to an actual class. The base-change isomorphism for
  the degree-zero subfunctor transports it back and commutes with the
  sheafification unit.
- `CurveAbelDifferencePointLifting.surjective_abelDifferenceMap_points_of_isSepClosed`
  first lifts the section represented by `j` to a degree-zero class `L`.
  The Hilbert scheme is smooth and geometrically integral over `k`, so
  its base change over `K` is smooth and nonempty. The theorem
  `Scheme.Hom.nonempty_fieldPoints` gives a `K`-point, defining a degree-`d`
  divisor `E`. The class `L ⊗ 𝒪(E)` has degree `d`, so the first lemma
  gives a divisor `D` in that class. The image of `(D, E)` under `α` is `j`
  by `lift_comp_curveAbelDifferenceMap`.

## Mathematical origin

The effectivity step uses the Riemann–Roch computation for curves in the
*Stacks Project*, *Algebraic Curves*, version `ed88ff78`, Lemma 5.2
(tag `0BS6`, PDF p. 11), with the genus and its base change in §8
(tags `0BY8` and `0BY9`, PDF p. 16). It adapts the proof of `exists_abelClass_eq`
for `d = g` from `WeilConjectures.AlgebraicGeometry.Picard.Jacobian` at commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`. The point-lifting statement follows
by applying effectivity to a representative of the difference class tensored
with the class of `E`. The module uses only `propext`, `Classical.choice` and
`Quot.sound` for its scheme surjectivity theorem.
