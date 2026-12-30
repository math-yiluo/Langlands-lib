# Local inertia on the global algebraic fundamental group

`Langlands.Endoscopy.Global.FundamentalGroupInertiaStatement` concerns a
connected reductive group $G$ over a number field $F$ and a finite place $v$.
Write $K=F_v$. Suppose $G_K$ satisfies `IsUnramifiedGroup v`, so it is
quasi-split over $K$ and has a split maximal torus over the fixed field of
inertia in the separable closure of $K$.

For **every** `ClosureMap F K` $b$, every $\sigma$ in `inertia v` and every
$x\in\pi_1(G)$, the statement is
$$
  \mathrm{fundamentalGroupGalois}(b.\mathrm{res}(\sigma))(x)=x.
$$
Here the module is computed over `AlgebraicClosure F` using the chosen
maximal torus and simply connected derived cover from
`Langlands.GroupScheme.AlgebraicFundamentalGroup`. The restriction is part
of the same closure map that specifies the embedding. The assertion imposes
no splitting hypothesis on that chosen global torus.

This is an internal comparison for the inertia condition in
`Langlands.Endoscopy.Global.QuasiSplitAuxiliary`. Its mathematical basis
is the description of $\pi_1$ by the cocharacter quotient. The equivariant
lattice comparison `LocalTorusComparison.chart` and its naturality for
torus morphisms apply to the map from the preimage torus to the maximal
torus. The preimage is a pullback, which commutes with base change.
Over the inertia fixed field, `algebraicFundamentalGroupComparison` allows
one to compute the action with a split maximal torus, whose cocharacters
are fixed. This module states the comparison.
