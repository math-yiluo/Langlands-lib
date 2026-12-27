# Roots are trivial on central rational points

Module `Langlands.GroupScheme.Rational.CentralPointRoots`.

## Source

Standard facts on reductive groups (for example Milne, *Algebraic Groups*, 2017, §21): over an
algebraically closed field the centre of `G(K)` consists of the points of the scheme-theoretic
centre, and every root is trivial on the centre. The Library already proves the second fact for
the image of a central subgroup scheme (`characterValue_root_eq_one_of_isCentral`,
`pointCharacters_root_eq_one_of_isCentral`). This module proves it for a single point that lies
in the scheme-theoretic centre `center G`, and shows that over a separably closed field such
points are exactly the rational points commuting with all rational points.

## Contents

- `mem_center_of_commute_rationalPoints`: let `K` be separably closed and `G` a smooth separated
  group scheme over `K`. A rational point `g` of `G` that commutes with every rational point lies
  in `(center G).carrier` at the terminal test scheme.
- `adjoint_eq_of_mem_center`: a `B`-point `g` of `G` in the scheme-theoretic centre acts
  trivially on the Lie algebra `lieKernel G B` through `adjoint G B g`.
- `characterValue_root_eq_one_of_mem_center`: let `i : T → G` be a homomorphism from a
  commutative group scheme over a field `k`, `s` a `B`-point of `T` and `α ∈ roots i`. If
  `i(s)` lies in the scheme-theoretic centre of `G`, then `α(s) = 1`
  (`Lie.characterValue α s = 1`).
- `pointCharacters_root_eq_one_of_mem_center`: the same conclusion, in the form
  `characterLattice.pointCharacters T U x α = 1`, for a point `x` of `T` over an affine test scheme
  `U` whose image in `G` lies in `(center G).carrier U`.

## Proofs

**`mem_center_of_commute_rationalPoints`.** Let `t : G → Spec K` be the structure morphism.
Consider the morphisms `x ↦ g x` and `x ↦ x g` from `G` to `G`, written `(t ≫ g) * 𝟙` and
`𝟙 * (t ≫ g)` in the group of morphisms `G → G`.

1. On a rational point `p` they give `g p` and `p g`, because `p ≫ t` is the identity of the
   terminal test scheme. These are equal by hypothesis.
2. `G` is reduced (`isReduced_of_smooth_over_field`), and its rational points are dense
   (`hasDenseRationalPoints_of_smooth_of_isSepClosed`). Morphisms to a separated scheme that agree
   on dense rational points are equal (`hom_ext_of_denseRationalPoints`). So the two morphisms
   are equal.
3. For a test scheme `T'`, a morphism `a : T' → Spec K` and a point `h : T' → G`, `a` equals
   `h ≫ t`. Composing the equality of step 2 with `h` gives `(a ≫ g) h = h (a ≫ g)`. This is the
   defining condition of `center G`.

**`adjoint_eq_of_mem_center`.** This is the proof of the Library's `IsCentral.adjoint_eq`, with
the centrality hypothesis applied to the single point `g`. The adjoint action is
`X ↦ ĝ X ĝ⁻¹` on dual-number points, where `ĝ` is the constant dual-number point of `g`
(`Lie.constant`). Since `g` is central, `ĝ` commutes with `X`, so `ĝ X ĝ⁻¹ = X`.

**`characterValue_root_eq_one_of_mem_center`.** This is the proof of
`characterValue_root_eq_one_of_isCentral`, with `adjoint_eq_of_mem_center` in place of
`IsCentral.adjoint_eq`.

1. Choose a nonzero vector `X` in the weight space of `α`.
2. Over `B`, `Ad(i(s))` acts on `1 ⊗ X` by the scalar `α(s)`, and by step 1 it also acts as the
   identity. So `(α(s) - 1) ⊗ X = 0`.
3. `X ≠ 0` and `k` is a field, so `α(s) - 1 = 0` (`eq_zero_of_tmul_eq_zero`).

**`pointCharacters_root_eq_one_of_mem_center`.** This is the proof of
`pointCharacters_root_eq_one_of_isCentral`.

1. Write `U ≅ Spec A` (`essImage_algSpec`) and transport `x` to an `A`-point `s`. Centrality
   passes to `s`, since precomposition preserves membership in `center G`.
2. Apply the previous theorem to `s`. Then return to `U` by `pointCharacters_algSpec_eq_one` and
   the naturality of `pointCharacters`.
