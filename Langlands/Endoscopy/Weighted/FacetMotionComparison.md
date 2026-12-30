# Comparing reductions for a full-rank subsystem

The two inputs to `originRestriction_of_sections` are internal conditions
for proving `OriginRestrictionStatement`. Both take a finite residue field
$k$ with $p=\operatorname{char}(k)$ and assume `WaldspurgerGood N (ringChar k)`
and `Module.finrank ℤ D.X ≤ N`.

* `OriginToralRigidityStatement` concerns a rational split chart normalized
  by words $W$. It asks that any geometric point fixing its whole toral
  tangent space pointwise under the adjoint action belong to its torus.
* `OriginSectionRestrictionStatement` takes a framed nonarchimedean local
  field with tame grading, an ambient generic chart normalized by $W$ and
  a restriction to a subsystem. For any corresponding pair of origin
  models, integrality of a geometric subgroup point must be equivalent to
  integrality of its image. If the first point reduces to one, the second
  must have residue of $p$-power order. This input needs no inclusion on
  the split side.

The reduction uses the additional hypotheses of `OriginRestrictionStatement`.
There is a compatible inclusion on the split side, with rational ambient
split chart normalized by the same words as the ambient generic chart.

For an integral point whose image is integral, `adjoint_restrict` compares
the two adjoint actions on the smaller Lie algebra. Lift the input residue
coordinates, use preservation of the origin bound to obtain residues of the
output, and insert zeros on the omitted roots. Naturality of the adjoint
action and the two origin model identities give the comparison.
`torus_restrict` lifts each smaller residue torus point using the common
character labels. Projectivity of the character lattice lifts its values
through the surjection on units, and the two torus restriction identities
identify both reductions.

The quotient of the ambient reduction by the image of the smaller reduction
fixes the toral tangent space. By the rigidity hypothesis it belongs to the
ambient torus, hence to the subgroup. Pulling the ambient reduction back
through the closed embedding therefore gives a homomorphism to the smaller
residue group. The differential inclusion is injective, so this homomorphism
and the original reduction have the same adjoint action. On the kernel of
the original reduction the new image has $p$-power order and trivial adjoint
action. `SplitChart.eq_one_of_adjoint_of_pow` makes it trivial.

Surjectivity of the original reduction now gives an endomorphism of the
smaller residue group. It agrees with the identity on the torus and after
the adjoint representation. `SplitChart.hom_ext_of_adjoint` makes it the
identity on the whole group, which proves the asserted compatibility.
