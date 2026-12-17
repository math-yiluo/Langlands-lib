# Germ decomposition of the normalization quotient

The local terms of `Langlands.Ngo.Hitchin.CameralWeightStatement` arise
from the normalization quotient on a curve finite over the scheme where
one takes the local terms. The following lemmas in
`Langlands.AlgebraicGeometry.Defect` derive the sheaf and module facts
needed for this decomposition. They are independent of the group action.

## Direct image

Let $Y$ be a Noetherian scheme of topological dimension one, $y:Y\to S$
finite, and $\xi:Z\to Y$ a curve normalization. Write
$Q=\xi_*\mathcal O_Z/\mathcal O_Y$ for the cokernel and $M=y_*Q$.
`pushforward_finite_support` shows that the support of $M$ consists of
finitely many closed points. Indeed, the open where $\xi$ is an
isomorphism is dense, so the complement is finite and consists of
closed points by `SimultaneousNormalization.finite_compl` and
`SimultaneousNormalization.closed_compl`. By `NormalizationQuotient.outside_support`
the support of $Q$ lies in this complement. Its image under $y$ is a
finite set of closed points since $y$ is closed. A germ of $M$ off that
image has a representative on an open disjoint from it. The section
of $Q$ on the inverse image vanishes since every germ there vanishes.

`pushforward_quasicoherent` and `pushforward_finite_type` follow from
the corresponding properties of $Q$ and the direct image results for
affine and finite maps, respectively. These two conclusions only use
finiteness of the maps, without dimension or Noetherian hypotheses.

## The germ maps

For any scheme module $M$ and any finite family $(x_i)$ of distinct closed
points containing its support, `germPi_bijective` gives a bijection
$$
  \Gamma(S,M) \longrightarrow \prod_i M_{x_i},\qquad s\longmapsto(s_{x_i})_i.
$$
Equality of these germs implies equality of all germs. Conversely,
represent each given germ on an open excluding every other listed point.
These opens together with the complement of the family cover $S$.
Their pairwise intersections for distinct indices miss the support, so the
sections and the zero section on the complement glue. This works for
an empty family and also when some of the displayed stalks vanish.

## Length of the stalks

If $S$ is locally Noetherian and $M$ is quasi-coherent of finite type with
finite closed support, `stalk_finiteLength` proves that every $M_x$ has
finite length over $\mathcal O_{S,x}$. On an affine neighborhood the germ
map is localization by `Stacks.ModuleStalkSpecialization.isLocalizedModule_germₗ`.
By `IsBaseChange.support_eq_preimage_comap` and
`Scheme.Modules.mem_support_sections_iff_mem_supp`, any prime in the
module support of $M_x$ maps to a point of the support of $M$. Such a
point is closed and specializes to $x$, so equals $x$. The map from the
spectrum of the local ring is injective on points, hence this prime must
be the maximal ideal. For a nonzero stalk, the support is nonempty, so
`isFiniteLength_of_support` applies. The zero case follows directly.
