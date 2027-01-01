# A copy respecting the Levi pair and the inner class of the chart

Use the towers $F\to V\to W$ and $F\to K\to W$ of `TorusLeviCopyStatement`.
Let $i:T\to G$ be the reference marking and $q:G\to A$ the map used for
the adjoint action. Suppose the reference marking is maximal after extension
through $K$ to $W$. Let $X$ be a marked twist over $V$ with connected
reductive group $J$. Let $H$ over $K$ have a marking $j:T_K\to H$ and
a chart $e$ over $\bar W$ carrying $j$ to $i$ after base change. Suppose
`MatchesMarkedTwistCopy` holds. This includes the adjoint quotient property
for $q$ over $W$ and a comparison up to adjoint action.

Suppose the marked chains in $H$ and $J$ have presentations by the two
extensions of a single $F$-cocharacter of $T$. `MarkedLeviCopyStatement`
gives `MatchesMarkedLeviCopy` for these chains. For an embedding of
$\bar V$ in $\bar W$ over $V$ there is an isomorphism $f:H_W\to J_W$
matching the tori and inducing a unique pair of compatible isomorphisms of
the parabolic and Levi terms. On geometric points the extended chart of
$X$ after $f$, transported by `copiedGroupIso` for $G$, is $e$ followed by
conjugation by $i(x)$ for one point $x$ of the reference torus over
$\bar W$. Thus any reference Levi containing that torus contains the
conjugator. The properness tests agree. If $V\to W$ is bijective and all
cocharacters of $(T_K)_W$ descend to $K$, the two tests of centrality of
all rational cocharacters in the corresponding Levi terms agree as well.

This is an internal step in Arthur, *A stable trace formula III*, §7,
(7.4) on p. 98 and the comparison of twists on pp. 100–101. It combines
`TorusLeviCopyStatement` with the marked chart extension and the
comparison part of `TorusLeviInnerStatement` for the full ambient groups.
The marked torus permits the explicit choice of conjugator.
