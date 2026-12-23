# Nilpotent leading terms through a geometric cyclic grading

`TameNilpotentStatement K` (`FacetModelTame`) asks that a compatibility
`K.holds f U L` between the coordinates `f` of a chart, a reduction `U` and a
cyclic reductive realization `L : M.Grading` forces `f.NilpotentLeading L`
(`FacetModelPieces`). The condition is about leading terms on toral orbits
of strictly greater depth. A `Residual.Grading` carries no Lie bracket and
no comparison with any chart, so the condition cannot follow from `L` alone.

This module works with the compatibility `geometricCompatibility` of
`FacetTameDescentModel`. It compares `L` with a geometric cyclic grading
(`GeometricGrading`, `FacetGeometricGrading`). The module states two
propositions, one over an
algebraic closure of the residue field and one over the finite residue
field. It proves that together they give `TameNilpotentStatement` for this
compatibility. It also derives `TameReductionStatement` from a tame descent
that uses this compatibility for both charts.

## The geometric compatibility

`geometricCompatibility` (`FacetTameDescentModel`) holds for
`f : C.Coordinates`, `U` and `L` when there are words `w : Words W` and a geometric cyclic grading
`Γ : GeometricGrading t v w` such that

- the chart `C` is normalized by `w` (`Chart.NormalizedBy`,
  `FacetNormalization`), and
- `L` descends from `Γ` (`Residual.Grading.Descends`).

The split chart `Γ.S` over the residue field is normalized by the same
words. This is the field `GeometricGrading.norm`, which uses
`SplitChart.NormalizedBy` from `FacetSplitChart`. Descent gives an
isomorphism `ψ` from the base change of `L.G` to `AlgebraicClosure k` onto
the base change of `Γ.S.G`. On every common grade `t.grade v d`, the Lie map
of `ψ` sends the base change of `L.lie d X` to `Γ.S.expand X`, both read in
the Lie algebra of the base-changed group through the inverse of
`Lie.kernelBaseChangeLinearEquiv`. The proofs below use only `ψ` and this
Lie clause. They do not use the fixed groups, the cyclic actions or the
Frobenius clauses of descent.

The condition does not involve the reduction `U`. It mentions the chart
only through `C.NormalizedBy w`. One proof of the condition for `L` and the
words `w` therefore serves every chart normalized by `w`, and in particular
both charts of `TameDescentStatement`.

Fixing the root vectors by words matters, and fixing them only up to a
linear identification of the graded pieces would not be enough.
Independent rescalings of the root coordinates that do not come from the
torus can change nilpotence. In `sl₂`, the matrix with rows `(1, 1)` and
`(-1, -1)` is nilpotent. Changing the sign of its lower root coordinate
gives a matrix of determinant `-2`, which is not nilpotent outside
characteristic two. No torus element fixes one root vector and negates the
opposite one.

## The two propositions

`FiniteFieldNilpotentDescentStatement`: let `G` be a connected reductive
group over a finite field `k` and `X` a rational Lie vector of `G`. Let `ψ`
be an isomorphism from the base change of `G` to `AlgebraicClosure k` onto
a group `H` over `AlgebraicClosure k`. Suppose some cocharacter of `H` has
the image of `X` under the Lie map of `ψ` in its strictly positive weight
span `Geometry.Building.cocharacterPositiveLie`. Then some cocharacter of
`G` defined over `k` has `X` in its strictly positive weight span. The
conclusion has exactly the shape of `Residual.Grading.Nilpotent`. For
`H` equal to the base change of `G` and `ψ` the identity, this is the
rationality of optimal destabilizing cocharacters over perfect fields
(G. Kempf, *Instability in invariant theory*, Ann. of Math. 108 (1978),
§4), applied to the adjoint representation. The general case reduces to it
by composing the cocharacter with the inverse of `ψ`. For matrix
representations, the theorem
`MatrixRepresentation.hasRationalLaurentContraction_of_geometricContraction`
proves the corresponding descent over perfect fields.

`ResidualLeadingInstabilityStatement` takes the hypotheses of
`TameNilpotentStatement` for one chart `C` normalized by words `w`: the
prime and rank bounds, the chart normalized by `w` and realizing `t`, the
position condition and the tame root values. Let `S : SplitChart R k` be a
split chart over the residue field normalized by the same words. Take a
depth `d`, a toral vector `X` all of whose valuations exceed `d`, and a
vector `y` of `f.lattice v d` on the geometric orbit of `X`
(`Chart.OnOrbit`). The statement says that `S.expand` of the leading term
`f.leading v d y` is contracted by a cocharacter of the base change of
`S.G` to `AlgebraicClosure k`. As in the descent clause, the vector is read
in the Lie algebra of the base-changed group through the inverse of
`Lie.kernelBaseChangeLinearEquiv`. This is the toral-orbit form of
J.-L. Waldspurger, *Endoscopie et changement de caractéristique*
(preprint), Lemma 3.3, together with the comparison of depths in its
Lemma 3.2(ii), which Waldspurger derives from J.-L. Kim and F. Murnaghan,
Lemma 2.2.1. The statement does not assume that `y` is nilpotent over the
local field, and it does not need the leading term to lie in the common
grade.

One route to the instability statement avoids buildings. Conjugate by a
torus point, over an algebraic closure of the local field, whose root values
are `B.power (v a)`. Rescaling `y` by `B.power d`⁻¹ then gives an integral
vector in split word coordinates, and its reduction has the leading term as
its coordinates. The rescaled vector is geometrically conjugate to a toral
vector of strictly positive valuation. So every integral invariant of
positive degree vanishes on the reduction. The Hilbert–Mumford criterion
over `AlgebraicClosure k` then gives a contracting cocharacter.

This module states the two propositions and does not prove them.

## Assembly

`Chart.Coordinates.nilpotentLeading_of_descends` proves
`f.NilpotentLeading L` from the two propositions, the hypotheses of
`TameNilpotentStatement` for one chart normalized by `w`, a geometric
cyclic grading `Γ` with the words `w`, and `L.Descends Γ`. Let `y` be a
lattice vector whose leading term lies in `t.grade v d`. The instability
statement applied to `Γ.S` makes `Γ.S.expand` of the leading term
geometrically contracted. The Lie clause of descent identifies that vector
with the image, under the Lie map of `ψ`, of the base change of
`L.lie d` of the leading term. The descent statement over the finite field
then gives the rational cocharacter that `L.Nilpotent` asks for.

`tameNilpotent_geometric` proves
`TameNilpotentStatement geometricCompatibility` from the two
propositions. The words, the grading and the normalization of the chart
come from the compatibility.

`tameReduction_of_geometric` derives `TameReductionStatement` from
`TameDescentStatement geometricCompatibility geometricCompatibility`, the
geometric compatibility on both charts, as `tameDescent_of_geometric`
(`FacetTameDescentModel`) produces it. It also uses the instability statement in the field universes `u` and `u'` and
the descent statement, through `tameReduction_of_pieces`.
