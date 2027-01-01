# A measured factorization through a face centralizer

Let $F$ be a nonarchimedean local field of characteristic zero and $P$ a source Levi chart for $N$ in $X$. Suppose $t$ maps a torus $T$ into $N$ and its composite $i$ in $X$ is maximal split. Fix a `SemistandardCompact` subgroup $K$ for $i$. Let $\zeta$ be a cocharacter of $T$ whose image in $N$ is central and fixed by the twist of $N$.

`ApartmentFaceSourceStatement` gives an intermediate source space $Y$ and source charts $L$ for $Y$ in $X$ and $Q$ for $N$ in $Y$. Their composite agrees with $P$ on the scheme inclusion and on the twisted point map. The induced torus map into $Y$ is maximal split and composes to $i$. The inclusion of $Y$ represents the centralizer of $i\circ\zeta$. The outer chart uses $K$ and its radical on rational points is the dynamic unipotent group for $i\circ\zeta$. The assertion concerns the composite embeddings. The parabolic of $P$ can be unrelated to the face determined by $\zeta$.

This intermediate assertion for `RationalFaceCharts` comes from dynamic Levi theory. The twist at the origin of $P$ fixes the ambient cocharacter, so its centralizer has an induced twist. The embedding of $N$ factors through it by centrality, and a defining cocharacter for $P$ provides the inner Levi chart. `IntermediateSourceStatement` supplies compatible source data for normalizing the two charts.
