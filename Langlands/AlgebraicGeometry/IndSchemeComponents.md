# Components of a sequential union on field points

Let $P$ present $F$ by schemes $X_n$ over a field $K$.
`Langlands.IndSchemePresentation.stageTopology` is the topology on
$X_n(K)$ induced by $|X_n|$. For $x,y\in F(K)$,
`P.sameStageComponent n x y` means that there are lifts of $x,y$ to
$X_n(K)$ in one connected component of that space of rational points.

`GeometricComponentsStatement` assumes each stage is of finite type.
For the final topology `P.geometricTopology` on $F(K)$ it asserts that
all connected components are open and that $y$ is in the connected
component of $x$ if and only if `P.sameStageComponent n x y` holds
for some $n$. The statement concerns the rational point spaces even
when the field is not algebraically closed.

This internal criterion supplies the openness used for component exactness
and describes geometric connectedness by a witness at one finite stage.
