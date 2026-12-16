# The common vertex on the wall of a prescribed root element

`Langlands.BruhatTits.SpecialCompact.rankOneRootSpecialVertex` proves
`RankOneRootSpecialVertexStatement.{u}`. Let `D` satisfy `SatisfiesGroupAxioms`,
write `B = D.base`, and suppose the relative roots are `{a, -a}`. For
`g ∈ Uₐ(F)` with `g ≠ 1`, the proof finds a special vertex in the chosen
reduced apartment at which `g` and both opposite factors lie in the same
compact subgroup. Only `D`'s apartment axioms are used from the group axioms.

## Geometry of the wall

`isSpecialApartmentVertex_of_rankOne_wall` treats any extended affine root `ψ`
vanishing at `x`. By AS 4, one of `ψ` and `2ψ` is an affine root `θ`, so
`θ(x) = 0`. By AS 3 the derivative of any affine root is the form of a
relative root `b`. On representatives of the quotient translation space,
this is evaluation at `b`. Since `b = a` or `b = -a`, the kernel is always
the kernel of evaluation at `a` on that quotient. Thus the wall of `θ`
is parallel to every affine root wall. The kernel criterion
`AffineRootSystem.isSpecialPoint_iff_ker` gives specialness at `x`, and
`AffineRootSystem.isVertex_of_isSpecialPoint` gives the vertex property.

## Membership in the compact subgroup

`mem_specialCompactSubgroup_of_rootValue_zero` works in arbitrary relative
rank under topology compatibility. It assumes `a` and `-a` are roots,
a nonidentity `g ∈ Uₐ(F)`, a normalizing opposite pair `(v,w)` and
`x.val a g = 0`. Valuation axiom V 5 and its consequence `opposite_snd`
give

\[
  x_{-a}(v) + x_a(g) = 0, \qquad x_{-a}(w) + x_a(g) = 0.
\]

All three values are therefore zero. Each element lies in its depth-zero
root filtration at `x`. By `rootFixer_singleton` and `rootFixer_le_parahoric`
these filtrations lie in `B.parahoricAt x`. Topology compatibility gives
`parahoricAt_le_compactStabilizer`, placing all three elements in the required
`G(F)¹` stabilizer of the image of `x`. Only the inclusion of the parahoric
in this stabilizer is used.

## Choice of point and factors

`rankOneRootSpecialVertexOfPair` accepts any given opposite pair. The
functional `ψ = B.reflectionFunctional ⟨a, ha⟩ g` belongs to the extended
system by `reflectionAffineRoots_eq`. AS 2 makes its derivative nonzero,
so `AffineRootSystem.exists_apply_eq_zero` gives `x` on its wall.
The geometric argument applies there and `coe_reflectionFunctional_apply`
identifies the vanishing of `ψ` with the value-zero hypothesis of the
membership argument.

Finally `rootRankOneFactorization` supplies a pair using the connected
reductivity and maximal split torus of `B`. Applying the given-pair result
with `hD.affineRootSystem.apartmentAxioms` yields the witnesses in
`IsSpecialVertexForRootElement`. For an assignment `A` with `hA : A.IsValid`,
the datum `A.datum F G hG` has the required witness `(hA F G hG).groupAxioms`.

This argument derives the rank-one conclusion from the Library's formulation
of Kaletha–Prasad Proposition 2.11.17, Axiom 4.1.6 and Proposition 1.3.43(3).
The two valuation identities implement the common-wall observation in
corrected Remark 4.1.7. The [statement page](RankOneRootSpecialVertexStatement.md)
gives the source editions, locators and scope.
