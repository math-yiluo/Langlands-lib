# Systems for full inverse images

Given a geometry `D` for $G$ and a proper group homomorphism $q:B\to G$,
`Preimage.K` uses $q^{-1}(K(x,b))$ at every depth $b$. For a finite central
extension as in `CoverCore`, `Preimage.ofExtension` obtains properness from
`Cover.proper` in `CoverCenter` when $B$ is a topological group. Continuity
and properness give openness and compactness of the new levels. The grid,
its incidence relation and its refinements are those of `D`. This avoids
any need for a local splitting or a neighborhood basis of inverse images
in $B$, which would all contain the kernel.

`Preimage.System` gives finite selections of simple smooth modules of
these full groups over a field $κ$, equivariant for $B$ acting on points
through $q$ and satisfying the face inequality. The modules need not
factor through $q$. Conjugation follows by applying $q$ to a conjugate.
Invariance under any subgroup mapping into a point stabilizer follows
from equivariance, in particular for the groups used to compare depths
and incident cells. The two face inequalities inside a cell identify
its selections. The trivial-class system has full support by `unit_simple`.

For $B$ a topological group, assume `Preimage.InvertibleLevels κ` for
floating and evaluation. The proofs adapt `LocalCenter.Float` and
`LocalCenter.Evaluation` to the inverse images. Inclusions pull back, so
`Sel.up_trans` gives both the face square and composition of floating.
`Sel.up_self` gives identity, `Sel.Moves.up` gives equivariance, and
`Sel.Finite.up` preserves finiteness up to isomorphism. As before, `floatLT`
adds the old depth to the cuts. `Sel.exists_up` and the definition of `up`
give preservation of support.

For smooth $B$-representations on spaces in `Type (max w uk)`, with $B$
in `Type w` and $κ$ in `Type uk`, the operators are natural and equivariant.
`Sel.Invariant.face_center` and `face_act` give the categorical and evaluated
face identities. `compare_fixed` and `Sel.act_up` give the center comparison
and unchanged evaluation for floating. Evaluated support detects occurrence
of selected simples and passes to faces by absorption. `eval_averaging`
identifies evaluation of the trivial-class system with averaging over the
whole inverse image.
