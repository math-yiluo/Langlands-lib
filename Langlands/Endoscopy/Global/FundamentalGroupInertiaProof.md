# Restriction of the fundamental group action to inertia

`Langlands.Endoscopy.Global.fundamentalGroupInertia` proves
`Langlands.Endoscopy.Global.FundamentalGroupInertiaStatement`. Let $K=F_v$ and
let $L$ be the fixed field of inertia in the separable closure of $K$.
The argument compares the global quotient directly with a quotient over
$L$. It only uses the split maximal torus supplied by the second part of
`groupUnramified`.

## Comparison of geometric quotients

First take an arbitrary extension $L/F$ of the number field and an
$F$-embedding $j:\bar F\to\bar L$. For a presentation $a$ of $\pi_1(G)$,
`extend` base changes the torus $T$, the derived subgroup and its simply
connected cover to $L$. The preimage torus $T_{\rm sc}$ is a pullback.
By preservation of that pullback, `extend_sc` identifies its base change
with the new preimage torus, compatibly with the projections to $T_L$.
This is the pullback argument of `Endoscopy.Rigid.Global.FundamentalCompletion`
with an arbitrary extension in place of the completion.

Apply `LocalTorusComparison.chart` to the geometric cocharacters of both
$T$ and $T_{\rm sc}$. The square with the projections commutes by
`LocalTorusComparison.chart_map` and `extend_sc`. Surjectivity on the
preimage torus gives equality of the transported images in `chart_coroot`.
Thus `Submodule.Quotient.equiv` identifies the integral quotients, and
on representatives the intertwining identity of `chart` compares the
action of $\tau\in\operatorname{Gal}(\bar L/L)$ with that of
`decompositionMonoidHom L j τ`.

If $G_L$ admits a split maximal torus, `split_action` uses
`algebraicFundamentalGroupComparison` to change to its presentation.
There every geometric cocharacter comes by base change from $L$ and is
fixed by `cocharacterLattice.galoisRepresentation_baseChange`. Triviality
passes to the quotient and back through the two injective comparisons.
This proves `fixed_of_split_extension` for the specified $j$.

## The actual restriction map

For the local field $K$, `fixed_embedding` uses
`SepClosed.absoluteInertiaFixedFieldEquiv` to embed $L$ into $\bar K$
with image fixed by the given $\sigma\in I_v$. Thus $\bar K$ is an
algebraic closure of $L$ on which $\sigma$ acts over $L$. In
`restrict_through`, choose an $L$-isomorphism $e:\bar K\to\bar L$ and
put $j=e\circ b.\mathrm{fieldEmbedding}$ and $\tau=e\sigma e^{-1}$.
`ClosureMap.fieldEmbedding_res` gives $j((b.\mathrm{res}\,\sigma)x)=\tau(jx)$,
which identifies the restriction in `fixed_of_split_extension` with the
given one. Finally `local_action` transports the split maximal torus of
$(G_K)_L$ to $G_L$ along the tower isomorphism. Specializing to the
chosen global presentation gives the claimed equality.
