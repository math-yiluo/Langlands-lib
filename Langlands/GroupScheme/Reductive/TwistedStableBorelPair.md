# A twisted automorphism with an inner semisimple power fixes a Borel pair

This module proves that an automorphism `τ` of a connected reductive group `A` over an
algebraically closed field of characteristic zero maps some Borel pair of `A` into itself
when a positive power of `τ` is the inner automorphism of a semisimple rational point `t`
fixed by `τ`. Such a `τ` is a semisimple automorphism. The conclusion is a case of
R. Steinberg's theorem that a semisimple automorphism of a connected linear algebraic group
fixes a Borel subgroup and a maximal torus in it (R. Steinberg, *Endomorphisms of linear
algebraic groups*, Mem. Amer. Math. Soc. 80 (1968), §7). The proof below follows the
classical route: first take a `τ`-stable Borel subgroup, then use the finite-order
automorphism that `τ` induces on the identity component of the centralizer of `t` in it.

## The statement

`TwistedStableBorelPairStatement` says: for every field `K : Type u` that is algebraically
closed and of characteristic zero, every group scheme `A` over `Spec K` with
`IsConnectedReductive A`, every automorphism `τ : A ≅ A`, every `m : ℕ` with `0 < m` and
every rational point `t : rationalPoints A` such that

- `(fun e : A ≅ A => e ≪≫ τ)^[m] (Iso.refl _) = A.innerIso t`, so that the `m`-fold
  composite `τ ≪≫ ⋯ ≪≫ τ` is conjugation by `t`;
- for every `n : ℕ` and every `ρ : MatrixRepresentation A (Fin n)`, the matrix
  `ρ.rationalMatrix t` is semisimple (`Module.End.IsSemisimple` of `Matrix.toLin'`);
- `rationalPoints.mapEquiv τ t = t`, so that `τ` fixes `t`,

there are a group scheme `B`, a commutative group scheme `T`, homomorphisms `i : B ⟶ A` and
`j : T.toGrp ⟶ A` with `IsBorelPair i j`, and automorphisms `e : B ≅ B` and
`d : T.toGrp ≅ T.toGrp` with `i ≫ τ.hom = e.hom ≫ i` and `j ≫ τ.hom = d.hom ≫ j`.

`IsBorelPair i j` says that `i` is a Borel subgroup, `j` is a maximal torus and `j` factors
through `i`. The two equations say that `τ` maps the image of `B` onto itself, restricting
to `e`, and the image of `T` onto itself, restricting to `d`.

`twistedStableBorelPair` proves the statement.

## A semisimple point of a Borel subgroup lies in a maximal torus inside it

`TwistedStableBorelPair.exists_maximalTorus_through_point`: let `G` be smooth, affine and
connected over an algebraically closed field, `i : B ⟶ G` a Borel subgroup, and `b` a
rational point of `B` whose image `b ≫ i` is semisimple in every matrix representation of
`G`. Then there are a commutative group scheme `T`, a homomorphism `f : T.toGrp ⟶ B` with
`IsMaximalTorus (f ≫ i)`, and a rational point `y` of `T` with `y ≫ f = b`.

The proof chooses a closed embedding `ρ` of `G` into a general linear group
(`affineLinearEmbeddingStatement`). The three private lemmas `exists_eigenbasis`,
`exists_diagonal_basis_change` and `exists_diagonalizable_subgroup_of_matrix` repeat the
private lemmas of the same names in `Langlands.GroupScheme.Absolute.SemisimplePointMaximalTorusProof`.
After a change of basis that diagonalizes `ρ(b)`, they give a diagonalizable closed subgroup
`L` of `B` through `b`: the intersection of `B` with the diagonal torus. `borelMaximalTorus`
gives a maximal torus `f` of `B` whose composite with `i` is a maximal torus of `G`. Then
`solvableTorusQuotient` and `solvableSplitExtension` write `B` as an extension of a torus
quotient `q` by its unipotent part. `isIso_comp_of_section_of_isUnipotent` makes `f ≫ q` an
isomorphism, so `f` composed with its inverse is a section of `q`.
`TrigonalizableSectionConjugacySmooth.exists_eq_comp_inner` shows that `L ⟶ B` factors
through the conjugate `f ≫ Int(v)` of this section by a point `v` of the unipotent part. The
torus `f ≫ Int(v)` of `B` then contains `b`. Its composite with `i` is the conjugate of the maximal torus `f ≫ i` by `v ≫ i`
(`innerIso_hom_comp`), so it is a maximal torus of `G`.

## Auxiliary lemmas

- `iterate_trans_hom_comp` (private): a compatibility `e₁ ≫ j = j ≫ e₂` of automorphisms
  passes to their `n`-fold composites.
- `aut_pow_asIso` (private): the `m`-th power of `Aut.of α` is the `m`-fold composite of
  `α`.
- `comp_eq_constantPoint` and `rationalPoints_map_innerIso_hom` (private): on rational
  points, `A.innerIso g` is conjugation `z ↦ g z g⁻¹`.
- `range_comp_le_pointCentralizer` (private): an automorphism of `B` fixing a rational point
  `x` carries the centralizer `B.pointCentralizer x` into itself (`mem_pointCentralizer`,
  `MonObj.mul_comp`).

## The proof of `twistedStableBorelPair`

1. *A stable Borel subgroup.* `automorphismStableBorel` gives a Borel subgroup `b : B ⟶ A`
   and an endomorphism `γ` of `B` with `γ ≫ b = b ≫ τ`. Since `b ≫ τ` is again a Borel
   subgroup (`IsBorelSubgroup.comp_iso`), its maximality makes `γ` an isomorphism `eB`.
2. *`t` lies in `B`.* Let `ψ` be the `m`-fold composite of `eB`. By
   `iterate_trans_hom_comp`, `ψ ≫ b = b ≫ Int(t)`. So conjugation by `t` maps `b(y)` to
   `b(ψ(y))` for every rational point `y` of `B`. Applied to `y` and to `ψ⁻¹(y)`, this shows
   that `t` normalizes the image of `B(K)`. The normalizer theorem `borelNormalizer` puts
   `t` in that image: `t = b(tB)` for a rational point `tB` of `B`.
3. *A maximal torus through `tB`.* `exists_maximalTorus_through_point` gives a maximal
   torus `f₀ : T₀ ⟶ B` of `A` inside `B` and a point `y₀` of `T₀` with `f₀(y₀) = tB`.
4. *The centralizer.* `pointCentralizer_isClosedRepresentable` represents the centralizer
   of `tB` in `B` by a closed subgroup `c : C ⟶ B`. `C` is affine and locally of finite
   type, hence smooth in characteristic zero (`affineCartierSmooth`).
5. *The restriction of `τ`.* `eB` fixes `tB`, because `τ` fixes `t` and `b` is a
   monomorphism. So `eB` and its inverse preserve the centralizer
   (`range_comp_le_pointCentralizer`) and restrict to an automorphism `eC` of `C`
   (`IsRepresentedBy.liftOfLE`, `cancel_of_mono`). `IdentityComponent.mapIso eC` is an
   automorphism `α` of the identity component `C⁰` (`identityComponent C`). Let
   `J : C⁰ ⟶ A` be the composite of the inclusion `identityComponentι C`, `c` and `b`. It
   is a closed subgroup with `α ≫ J = J ≫ τ`. The image of `J` centralizes `t`, so
   `J ≫ Int(t) = J` (`comp_innerIso_hom`, `hom_ext_points`). With
   `iterate_trans_hom_comp` and `aut_pow_asIso`, `α ^ m ≫ J = J ≫ Int(t) = J`, so
   `α ^ m = 1` because `J` is a monomorphism.
6. *A stable maximal torus of `C⁰`.* `C⁰` is smooth, affine and connected, and solvable
   because it embeds in `B` (`IsSolvableGroupScheme.of_mono`).
   `solvableFiniteOrderStableMaximalTorus` gives a maximal torus `jS : S ⟶ C⁰` and an
   endomorphism `β` of `S` with `β ≫ jS = jS ≫ α`.
7. *It is a maximal torus of `A`.* `T₀` is commutative and contains `y₀`, so `f₀` lands in
   the centralizer of `tB`. It factors through `c` (`IsRepresentedBy.liftOfLE`) and, `T₀`
   being connected (`IsTorus.connectedSpace`), through `C⁰` (`IdentityComponent.factor`).
   Its composite with `J` is the maximal torus `f₀ ≫ b` of `A`. Maximal tori of the smooth
   connected solvable group `C⁰` are conjugate (`solvableMaximalTorusConjugacy`), so
   `MaximalToriAreConjugate.isMaximalTorus_comp` makes `jS ≫ J` a maximal torus of `A`.
8. *Conclusion.* `FiniteOrderStableMaximalTorus.exists_aut_of_comp_eq` makes `β` an
   automorphism `dS` of `S`. The Borel pair is `(b, jS ≫ J)`: `jS ≫ J` factors through `b`
   by `jS ≫ identityComponentι C ≫ c`. `eB` and `dS` satisfy the two equations, the second
   by `β ≫ jS = jS ≫ α` and `α ≫ J = J ≫ τ`.

The proof depends on the standard axioms `propext`, `Classical.choice` and `Quot.sound`
only.
