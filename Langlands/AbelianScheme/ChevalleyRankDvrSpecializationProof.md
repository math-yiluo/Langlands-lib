# Specialization of the geometric affine rank over a discrete valuation ring

`Langlands.AbelianScheme.chevalleyRankDvrSpecialization` proves
`ChevalleyRankDvrSpecializationStatement`. For a smooth commutative group
with geometrically connected fibres over a discrete valuation ring $R$, an
upper bound on the geometric affine rank at the closed point also holds at
the generic point. This is the specialization step in the proof of the
affine-rank part of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Lemma 5.6.3.

Let $K$ be the fraction field and $E$ an algebraic closure. Choose ranks and
a quotient for the fibre over $E$. Geometric connectedness lets us use the
whole fibre as identity component. Its affine kernel is a smooth closed
subgroup of dimension equal to the generic affine rank $d$.

## Finite coefficients

`finite_model` first applies `FiniteCoefficient.groupModel` to the smooth
affine kernel. The coefficient algebra is a finitely generated subalgebra
of $E$ over $K$, hence a finite extension field. Transport the inclusion by
the group isomorphism of the model and the comparison for iterated base
change. `exists_closed_model` descends this homomorphism to a further finite
extension by `FiniteCoefficient.homGeneral`. After extension to $E$ it is a
closed immersion by the defining comparison square, so faithfully flat
descent gives a closed immersion over the finite extension $F$ itself. The
subgroup is affine and becomes smooth of dimension $d$ over $E$.

## Applying the dimension bound

`dominating_dvr` takes a discrete valuation subring of $F$ dominating $R$.
The resulting map of spectra takes the closed point to the closed point,
and the two maps from $\operatorname{Spec}F$ to $\operatorname{Spec}R$ agree.
Use the algebraic closure of the new residue field to evaluate the closed
fibre. `bound_at` compares this choice with the original geometric witness
via `chevalleyRanksWellDefined`, giving a quotient with smooth kernel of
dimension $t\leq n$.

The group over $R$ is separated by `GroupScheme.smoothConnectedSeparated`.
It is quasi-compact by the criterion for residue fibres, using smoothness
and connectedness over each residue field. After base change to the
dominating ring, its generic fibre contains the affine subgroup above.
`compare_model` transports the subgroup and the closed-fibre quotient
along the pullback comparison isomorphisms. The theorem
`dvrAffineSubgroupRankBound` then gives $d\leq t$, hence $d\leq n$.
