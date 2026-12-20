# The Harish-Chandra class in lifted exponential charts

`kpCoverHarishChandra` proves `KPCoverHarishChandraStatement` for a
finite central cover $p:E\to G$ of a linear real reductive group of inner
type. The proof starts from `RealReductiveGroup.isHarishChandraClass` on
$G$.

The exponential charts on $G$ and the lifted charts on $E$ use the same
model space. Both `expChartLieEquiv` and `coverLieEquiv` act as the
identity on vectors, so the two brackets agree there. The two derivatives
of conjugation, at $g\in E$ and $p(g)\in G$, also agree because each is
the ordinary adjoint action of $p(g)$. The proof transports the central
radical and inner complex adjoint conditions together via the model-space
formulation in `HarishChandraRegularCharacterProof`. Finiteness of the
components of $E$ follows from `finite_connectedComponents_cover` applied
to a minimal parabolic pair.

The image $p(E^0)$ is contained in $G^0$ by continuity. It is an open
subgroup since $E$ is locally connected and $p$ is open. Being closed as
well, it contains $G^0$. Taking commutators shows that the derived subgroup
of $E^0$ surjects onto that of $G^0$. Hence the centre of the former maps
into the finite centre of the latter. Choosing a section of the surjection
embeds the former centre as a set into the product of the latter centre
and $\ker p$, by recording the image of each element and its quotient by
the chosen lift. This proves finiteness of the derived centre upstairs.
