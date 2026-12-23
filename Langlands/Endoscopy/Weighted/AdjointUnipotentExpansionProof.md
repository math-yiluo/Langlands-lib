# First-order expansion on a dynamic unipotent subgroup

`GradedNilpotent.adjointUnipotentExpansionStatement` proves both clauses
of `AdjointUnipotentExpansionStatement`. Let `H` be a smooth affine group
over a field `k`, let `G` be affine and locally of finite type over `k`,
and fix a homomorphism `ρ` from `H` to `G` and a cocharacter `χ` of `H`.
Weights on the target use the composite of `χ` with `ρ`.

The filtration argument comes from the description of dynamic subgroups
in Conrad, Gabber and Prasad, *Pseudo-reductive groups*, second edition,
Propositions 2.1.8, 2.1.10 and 3.3.6 and Lemma 3.3.8. The statement page
explains the connection with successive quotients. Here homogeneous
polynomial coordinates give a direct construction of the rational lift.

## Lifting a tangent vector

`GradedNilpotent.Expansion.Matches χ u z r` compares the rational point
`u` with the tangent vector `z` in the affine model of the source group.
For every homogeneous function of weight at most `r`, its value at `u`
equals its value at the identity plus its dual-number coefficient at `z`.
The weights are characters of the split torus, tested over all algebras.

`matches_zero` uses the equations of the dynamic unipotent subgroup to
give this equality for any of its rational points when `z = 0` and `r = 0`.
`exists_matches` realizes a tangent vector of positive weight `r` by
one rational point for all the functions at once.

The proof works first for a corepresented group with a split torus
action. For a nonzero character `a`, cut down to the subgroup defined by
`cyclicTail a r`. The weight tangent of weight `r • a` lies in this
subgroup over the dual numbers, since every excluded component has
zero differential on it and it reduces to the identity. Smoothness
and affineness of `H` supply formal smoothness and finite type of its
coordinate algebra over `k`. Under these hypotheses the polynomial
coordinates from `exists_aeval_bijective_cyclicTail` have degrees at
least `r`. Prescribe each coordinate of a rational point to be the
dual-number coefficient of that coordinate on the tangent. In degree
`r` every monomial is linear, so `exists_point` gives the required
equality on the entire homogeneous component. The counit vanishes in
this nonzero weight. Lower weights restrict
to constants, giving `match_point`. The affine model and the comparison
of tangent weights with Lie weights transfer the result to the source.
For the identity character of the multiplicative group, the subgroup
cut out by the tail beginning at `r ≥ 1` lies in the tail beginning
at `1`, which is the dynamic unipotent subgroup.

## Weights of adjoint coordinates

Use `Lie.FiniteCoordinates.homogeneousBasis` for conjugation through
`ρ` and the split torus acting through `χ`. Write `v i` for the integer
weight of basis vector `i`. Scalar extension of this basis gives
coordinates on the Lie kernel of `G` over every test algebra `A`.
`equiv_weight` expands a vector in that basis and applies the defining
eigenvector equations. Its `i`th coordinate scales by the character
of weight `v i`.

Fix a vector `Y` of weight `w`. The function `coefficient` at an
`A`-point `x` of `H` reads coordinate `i` of `Ad(ρ x) Y_A`, where
`Y_A` is the scalar extension of `Y`. This is natural in `A`, so
evaluation at the universal point produces a regular function `f`
on `H` with those values (`exists_coefficient`). For every torus point
`s` over `A`, the identity

\[
 s^w f(\chi(s)x\chi(s)^{-1}) = s^{v_i} f(x)
\]

follows by moving the action of `χ(s)` on `Y_A` through the adjoint
representation and using `equiv_weight` on the output. Cancelling the
unit `s^w` gives homogeneity of weight `v i - w`. Testing over all
algebras detects characters even when `k` is finite.

## The two bounds

If `v i ≤ w + r`, apply `Matches` to `f`. By `eval_rational` and
`eval_tangent` in `AdjointUnipotentEvaluation`, the three evaluations
give the coordinates of `Ad(ρ u) Y`, `Y` and `[dρ(z), Y]`, respectively.
The bracket has the conjugating vector on the left. The dual-number
calculation also applies when `ρ` is inseparable. Hence `low_coordinate`
gives zero in that coordinate of the difference
`Ad(ρ u) Y - Y - [dρ(z), Y]`. Expanding in the basis, `of_matches`
puts all remaining terms in `weightAtLeast` at `w + r + 1`.

For any rational unipotent point in the dynamic subgroup, take `r = 0`
and `z = 0` using `matches_zero`. This gives the bound `w + 1`.
For a positive weight `j`, use `exists_matches` at `r = j` before
choosing `w` or `Y`. The same rational point therefore gives the
bound `w + j + 1` for every input weight and vector.
