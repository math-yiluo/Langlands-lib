# The regular orbit of the Kostant section

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), §1.2, p. 10, states in Lemma 1.2.3 that the restriction of
$\chi$ to the regular open is smooth with homogeneous geometric fibres.
The preceding paragraph describes regularity of the section and geometric
conjugacy. The proof of Lemma 2.1.1 on pp. 29–30 uses smooth surjectivity
for the action relating points of equal characteristic.

`Langlands.Ngo.RegularOrbitStatement` uses the split pinning and field
bound of §1.2. For any scheme realization $b$ of the adjoint action,
characteristic map $\chi$ and Kostant section $\epsilon$ satisfying their
defining properties, it asks for smoothness of the restricted $\chi$ and
for the family orbit map

$$
   G\times\mathfrak c\longrightarrow\mathfrak g,\qquad
   (g,a)\longmapsto\operatorname{Ad}(g)\epsilon(a)
$$

to factor through the regular open as a smooth surjection. This is the
form of the homogeneous space assertion with a specified base point in
each fibre. In particular the orbit map is over $\mathfrak c$, by
invariance and the section equation. Smooth surjectivity here includes
a separability assertion beyond transitivity on geometric points. The
module states these two smoothness results and does not prove them.

The following implications are proved in Lean for an arbitrary family and
action satisfying `SmoothSectionOrbit`. Composition with the open immersion
is smooth, and evaluation at the group identity puts the entire family
in the open. Given an invariant map admitting this family as a section,
`sectionOrbit_comp_of_invariant` identifies the parameter of a translate
by composing with the invariant map. Over an algebraically closed field,
surjectivity and local finite type give an actual lift of a geometric
point through the orbit map by `exists_rationalPoint_lift_of_mem_range`.
Projecting the lift gives a group element and the required parameter.
For two points with the same parameter, the second group element times
the inverse of the first carries the first point to the second. Finally
`SmoothSectionOrbit.adjoint_conjugate` uses `IsCharacteristicMap.adjoint_hom`
and injectivity of `Lie.vectorPoints` to express the conjugation equation
on the original dual-number kernels.
