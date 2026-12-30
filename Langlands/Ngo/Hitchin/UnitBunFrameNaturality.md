# Change of parameter for arrows between framed torsors

Take a framed pair $(L,P)$ over $U$ and a framed pair $(M,Q)$ over $T$.
For $f:S\to U$ and $g:S\to T$, `Framing.arrows` applies `homEquiv` to the two
restricted framings. To use these equivalences on point fibres, one needs their
naturality for every further map $h:R\to S$.

`Framing.Compatible` characterizes corresponding arrows $v:f_Z^*L\to g_Z^*M$
and $e:f_X^*P\to g_X^*Q$ using the original framings. At $a:V\to X_S$ project a
point of $f_X^*P$ and its image under $e$ to points of $P$ and $Q$. The frame
of the second point must be the frame of the first followed by the pullback of
$v$ along $\ell_a$. The two composites into $X_U$ and $X_T$ may be given by
any maps with the requisite equalities. The lemma `compatible_iff` recovers the
formula on restricted framings by cancelling the comparison isomorphism on the
target line.

`project_pair` projects a point over $R$ to a point over $S$ and proves both
identities needed for the points of $P$ and $Q$. It uses the projection formulas
`ArrowDescent.cmp_pr` and `ArrowDescent.rmap_pr` for composition comparisons and
pullbacks of torsor arrows. `StackPullback.pullHom_reindex` expresses the two
pullbacks along $h$ as pullbacks along the corresponding maps of families.
Applying compatibility to the projected point and using `pullHom_pullHom` on
the line bundle side proves `compatible_pull`, since the two maps from
$V\times_X Z$ to $Z_S$ agree by `leg_comp`. By `Framing.ext`, an arrow
compatible with a given line bundle morphism is uniquely determined by its
effect on every frame (`arrows_eq`). Applying this uniqueness on $R$ to the
pulled-back arrow proves `arrows_natural`.
