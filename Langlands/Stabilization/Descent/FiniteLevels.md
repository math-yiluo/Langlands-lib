# Levels at almost all places

Let \(G\) be an affine group scheme over a number field. From a compact
open subgroup \(C\) of \(G(\mathbb A_f)\), `Levels.ofCompactOpen` forms
levels with the full group at infinity and the projection of \(C\) at
each finite place. The local images are open because single-place insertion
is continuous and splits the projection. Uniform integrality follows from
`AdelicGroupPoints.isUniformlyIntegral_of_le_finiteLocalImage`. The
preimage of \(C\) under the finite projection supplies a neighbourhood of
the adelic identity. For \(G\) of finite type, `Levels.standard` uses
`FiniteAdelicGroupPoints.compactOpenSubgroup` to make such a choice.

For any `Levels` and any neighbourhood of the identity in
\(G(\mathbb A_F)\), `eventually_ofPlace` shows that the neighbourhood
contains every single-place insertion from the local level outside a
finite set of places. Indeed the preimage under the continuous product
lift contains a basic neighbourhood, imposing conditions on only finitely
many coordinates. Apply this result to the neighbourhood supplied by a
second family of levels, and interchange the families. The two families
then agree almost everywhere (`eventually_eq`).

In particular, a local containment at almost all places as in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
VII.6.5–6, can be checked with any choice of levels satisfying these
conditions. The result does not select a particular integral model at an
exceptional place.
