# Automorphisms of adjoint groups have finite outer order

`IsAdjoint.exists_iterate_eq_innerIso` gives the rational iterate formula in any field universe in characteristic zero. `adjointOuterFiniteOrder` specializes it to `AdjointOuterFiniteOrderStatement`.

This module proves that every automorphism of a connected reductive adjoint group over
a field of characteristic zero has a positive power that is an inner automorphism by a
rational point. Over an algebraically closed field this is the finiteness of the outer
automorphism group of an adjoint group. The outer automorphism group is the group of
automorphisms of the based root datum (B. Conrad, *Reductive group schemes* (2014),
SGA3 summer school notes, Proposition 7.1.6, pp. 243–244). The roots of an adjoint
group span its character lattice, so this group is finite. The field case then follows
by Galois descent of the conjugating point. The centre of an adjoint group is trivial,
and this makes the conjugating point unique and hence Galois-invariant.

## The statement

`AdjointOuterFiniteOrderStatement` says: for every field `F : Type` of characteristic
zero, every group scheme `A` over `Spec F` with `IsConnectedReductive A` and
`IsAdjoint A`, and every automorphism `α : A ≅ A`, there are `m : ℕ` with `0 < m` and
`x : rationalPoints A` with

`(fun e : A ≅ A => e ≪≫ α)^[m] (Iso.refl _) = A.innerIso x`.

The left side is the `m`-fold composite `α ≪≫ ⋯ ≪≫ α`. This is the iterate form used by
`FiniteGeometricOuterOrder` in `Langlands.Endoscopy.SimultaneousTransfer.Source`.
`A.innerIso x` is conjugation by the rational point `x` (`GroupScheme.innerIso`). The
hypothesis `IsConnectedReductive A` is implied by `IsAdjoint A`. It is kept in the
statement so that the statement can be applied in that form.

`adjointOuterFiniteOrder` proves the statement.

## Algebraically closed fields

- `RootPairing.Equiv.indexHom_injective_of_rootSpan_eq_top`: if the roots of a root
  pairing span the weight space, an automorphism of the pairing is determined by its
  permutation of the roots. The weight map is linear and agrees with the identity on the
  spanning family of roots.
- `RootPairing.Equiv.finite_aut_of_rootSpan_eq_top`: with finitely many roots spanning
  the weight space, the root pairing has finitely many automorphisms.
- `IsAdjointQuotient.exists_basePoint_lift`: over an algebraically closed field, a
  rational point of the adjoint quotient lifts to a rational point of the group. The
  quotient map is surjective and locally of finite presentation, and over an
  algebraically closed field every closed point of the target is the image of a
  rational point (`exists_rationalPoint_lift_of_mem_range`).
- `IsAdjoint.exists_pow_eq_innerIso` (`k` algebraically closed): for every automorphism
  `α` of an adjoint `A` there are `m > 0` and a rational point `n` with
  `(Aut.of α) ^ m = Aut.of (A.innerIso n)`.

  Proof. Choose a split maximal torus
  (`exists_isMaximalTorus_isSplitTorus_of_isSepClosed`), a split pinning
  (`splitPinningExistence`) and an adjoint quotient `q : A ⟶ A'`
  (`adjointQuotientExistence`). The pinned automorphism theorem `pinnedAutomorphismGroup`
  gives a homomorphism `π` from `Aut A` to the automorphisms of the based root datum.
  Its kernel is the image of `A'(k)` acting by the inner action. By
  `IsAdjoint.rootSpan_eq_top` the roots span the character lattice, so the target of
  `π` is finite. Take `m` to be the order of `π (Aut.of α)`. Then `(Aut.of α) ^ m` lies
  in the kernel, so it is the inner action of a point of `A'(k)`. Lift that point to
  `n ∈ A(k)` and identify the inner action of its image with `A.innerIso n`
  (`SplitPinning.innerAction_basePointIso_lift`).

## Auxiliary lemmas

- `aut_pow_asIso`: the underlying isomorphism of `(Aut.of α) ^ m` is the iterate
  `(fun e => e ≪≫ α)^[m] (Iso.refl _)`. Induction on `m`, with
  `a ^ (m + 1) = a * a ^ m`. Multiplication in `Aut X` composes in the order of
  `Function.comp`.
- `mapIso_iterate_trans`: a functor carries this iterate to the iterate of the image
  automorphism.
- `rationalPoints_map_innerIso_hom`: on rational points, `A.innerIso g` acts by
  `z ↦ g * z * g⁻¹` (`comp_innerIso_hom`; the constant point of `g` over the base is
  `g`).
- `exists_rationalExtend_of_forall_fixed`: suppose every element of `E` fixed by all
  `K`-automorphisms of `E` lies in `K`. Then a rational point of the base change of an
  affine `G` to `E` that is fixed by every coefficient conjugation `rationalConjugate`
  is the extension `rationalExtend` of a rational point over `K`. The proof is the
  proof of `exists_rationalExtend_of_fixedAut` in `Langlands.Ngo.Counting.PicardPoints`,
  with all automorphisms in place of a single one. The coordinate homomorphism of the
  point takes values in the fixed elements, hence in `K`.
- `IsAdjoint.eq_one_of_forall_commute` (`k` separably closed): a rational point `w` of an
  adjoint group that commutes with every rational point is `1`.

  Proof. `A` is smooth, hence reduced (`isReduced_of_smooth_over_field`) with dense
  rational points (`hasDenseRationalPoints_of_smooth_of_isSepClosed`), and affine, hence
  separated. By `hom_ext_of_denseRationalPoints`, the
  underlying morphism of `A.innerIso w` is the identity. Conjugation by `w` is
  therefore trivial on points over every test scheme, so `w` lies in the scheme-theoretic
  centre. That centre is trivial (`IsAdjoint.center_eq_bot`).
- Two private lemmas: base change along a flat surjective morphism is faithful on
  homomorphisms; and coefficient conjugation commutes with base-changed homomorphisms
  on rational points (naturality of `affinePointsTarget`).

## Proof of `adjointOuterFiniteOrder`

Let `K` be the algebraic closure of `F`, and write `A_K`, `α_K` for the base changes.
`A_K` is adjoint (`IsAdjoint.baseChange_fieldExtension`). By
`IsAdjoint.exists_pow_eq_innerIso` there are `m > 0` and `y ∈ A_K(K)` with
`α_K ^ m = Int(y)`. By `aut_pow_asIso` and `mapIso_iterate_trans`, `α_K ^ m` is the base
change of the iterate `φ = α ≪≫ ⋯ ≪≫ α` over `F`.

For `σ ∈ Aut(K/F)`, coefficient conjugation `ρ = rationalConjugate F K A σ` is a group
automorphism of `A_K(K)`. It commutes with the action of `φ_K` on points, because `φ_K`
is a base change. For every point `z`,

`ρ(y) ρ(z) ρ(y)⁻¹ = ρ(y z y⁻¹) = ρ(φ_K z) = φ_K(ρ z) = y ρ(z) y⁻¹`.

Since `ρ` is surjective, `y⁻¹ ρ(y)` commutes with every point of `A_K(K)`, so
`ρ(y) = y` by `IsAdjoint.eq_one_of_forall_commute`.

The extension `K / F` is Galois because `F` has characteristic zero
(`IsAlgClosure.isGalois`). Its fixed elements lie in `F`
(`InfiniteGalois.mem_range_algebraMap_iff_fixed`). By
`exists_rationalExtend_of_forall_fixed`, `y` is the extension of some `x ∈ A(F)`. Base
change carries `A.innerIso x` to `Int(y)` (`baseChange_innerIso_hom` and
`rationalExtend_eq_baseChangeBasePoint`). So `φ` and `A.innerIso x` agree after base
change to `K`. Base change along `Spec K → Spec F` is flat and surjective
(`fieldExtension_fpqc`), hence faithful, and therefore `φ = A.innerIso x`.
