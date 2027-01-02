# Base transfer for unit and simple discriminants

`simpleBaseTransfer` proves `SimpleBaseTransferStatement`, the local count
comparison formulated in `SimpleBaseTransfer` for the base terms of
Halleck-Dubé, Lemmas 16.20–16.22, including (16.4.2). The proof uses the
local base counts and their integral support. It applies to an arbitrary
homomorphism of the indicated finite groups.

Write $S$ for the inducing roots, $M$ for the original Levi roots and $q$
for the residue cardinality. Let $C_{\rm st}$ denote the induced stable
count and $C_{\rm inv}$ the original count with the inverse-parameter
character. For root product orders $n$ on $S$ and $n+2r$ on $M$, the result
is

$$
 C_{\rm st}\ne 0,\qquad C_{\rm inv}=q^r C_{\rm st},
 \qquad n,r\in\mathbb N,\quad n+r\leq 1.
$$

There are three possible pairs of orders. At $(0,0)$,
`RootInduction.countTransfer_of_unit` gives both counts equal to one. At
$(0,2)$, `RootInduction.countTransfer_of_two` gives stable count one and
original count $q$. The remaining case $(1,1)$ is proved here in
`RootInduction.countTransfer_of_one`.

For $(1,1)$, `onePair_of_one` gives a single exceptional pair of roots of
valuation $1/2$ in $M$, with a root $i$ in $S$. Reflection closure puts its
opposite in $S$ as well. `restrict_onePair` gives the corresponding pair in
the induced datum. The toral coordinates project and restrict to integral
parameters, and `productOn_base` preserves the inducing product. Hence
`base_ord_iff` gives Levi discriminant order one on both sides. The induced
Weyl order divides the original one.

Choose toral models and apply `exists_unramifiedIntegralOrbit_of_one` on
each side. This gives rational translates in the two Lie lattices and
transitivity on each integral geometric orbit over the maximal unramified
extension. The translates can be chosen independently.

Choose ordinary charts and pass to the induced chart on the original
centralizer torus. By `translated_units_iff`, each translated integral
subgroup is given by the unit conditions on all characters and the depth
$1/2$ congruence on the exceptional root. `inducedChart_character` identifies
the induced labels with their images under the character lattice equivalence.
Surjectivity gives the same family of unit conditions, and the root identity
for the restriction identifies the congruences. The two subgroups therefore
coincide.

Finally `countTransfer_of_translates` compares the integral supports and
position counts. The common subgroup gives the same support indices, on
which the original character is trivial. An integral translate on the
induced side supplies nonvanishing. This proves equality with exponent
zero without requiring the stable count in this case to equal one.
