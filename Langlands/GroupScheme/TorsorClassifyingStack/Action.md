# The action on the descended sheaf

For a datum $D$ over a family $U_i\to X$, `Family.action` gives the sheaf
of compatible local points the structure of a `PresheafTorsor.Action`
for the group over $X$, provided the underlying sieve covers. The
construction derives the action from the local torsors and the equivariance
of their transition arrows.

On a test scheme $V$ with a factorization through $U_i$, `Route.grp`
identifies points of the group over $X$ with points of the group over $U_i$.
Both are computed via points of $G$ over $S$. The pullback projection
formula `grp_left` gives naturality. `secEquiv_smul` uses the projection
identity `ArrowDescent.proj_smul` from `TorsorClassifyingPrestack` to account
for the change of group in `reindex`. Hence `send_smul` and
`Route.transfer_smul` show that the local actions respect transitions.
Acting pointwise after restriction of the group element defines `Family.act`.
The group laws and naturality follow on each test arrow.

For two sections over $V$, evaluation at a factorization reduces the
existence and uniqueness of the group element carrying the first to the
second to `FppfTorsor.simplyTransitive` on the corresponding local torsor.
To treat all $V$, pull the covering sieve back to $V$. On each member the
local difference is unique, so the differences form a compatible family by
`map_act`. Subcanonicity glues them to a group point over $V$. Evaluation
on every factorization shows that it acts as required. Separatedness gives
uniqueness, proving `Family.simplyTransitive`.

For affine $G$, `solution_nonempty` takes the fppf surjective representation
from `Family.exists_representation`. The construction `representedAction`
in `Langlands.GroupScheme.RepresentedPresheafTorsor` supplies the scheme
action. Its equivariance formula and its invertible shear give a `Solution`,
which records the actual torsor and its equivariant representing bijections.
