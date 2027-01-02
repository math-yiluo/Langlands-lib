# Invariant centers and restriction

Work over a field $κ$ with subgroups of a topological group $G$. For
$H\le J\le N_G(H)$, `fixedCenter κ H J` is the subalgebra of $Z(H)$
invariant under $J$. Its condition `ZMoves` intertwines the two values of
a central element along every linear equivalence transporting actions by
conjugation. `ZMoves.iff_pull` identifies this test with equality under
`pullCenter`, the algebra map obtained by precomposing with transport of
modules. One direction tests the tautological conjugating equivalence of
`shift_conj`. The other uses naturality on the morphism out of the shifted
module given by `Conj.arrow`.

`compare h n` maps this invariant algebra to $Z(J)$, acting on a smooth
$J$-module by its given value on restriction (`value_compare`). Invariance
applied to translation by each $j\in J$ gives equivariance. Naturality
follows by restricting arrows, and the algebra laws hold componentwise.
If $H$ is open in $G$, `compare_injective` uses `induction_unit` to embed
every smooth $H$-module into the restriction of a compact induction.
Naturality on these injections detects equality. `compareNormal` gives
the map directly to $Z(G)$ for a normal subgroup of $G$.
`compareNormal_injective` uses the previous injection with $J=\top$,
viewing every module of that subgroup as a module of $G$. In particular
this covers an arbitrary open normal subgroup of the upper group itself.

`compare_trans` treats $H\le J\le L$ with the three normality conditions
for these comparisons. An $L$-invariant input has $L$-invariant image in
$Z(J)$ by restriction of conjugating equivalences. Restricting twice gives
the direct action. `pull_fixed` conjugates the invariance test by writing
the new group element as $gjg^{-1}$, and `pull_compare` gives the commuting
square for simultaneously conjugated inclusions by `Conj.restr`.

For compact $H,J$ of invertible pro-order, `Sel.Invariant.compare_fixed`
identifies the image of a selection projector with the projector of its
upper incidence selection, by `Sel.act_up` on every smooth object. In the
opposite direction `fixed_selection` transports the identity-action test,
so `selected_compare` gives that same incidence formula for every invariant
idempotent by `center_selected`. Thus the constituent criterion in
`LocalCenter.Incidence` applies, and for $H$ open in $G$ `finite_compare`
follows from `Sel.Finite.up`.
