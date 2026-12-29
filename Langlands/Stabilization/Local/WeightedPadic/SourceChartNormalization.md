# Normalizing a parabolic chart in a tower

`SourceChartNormalizationStatement` is an internal step for constructing compatible source constant terms in rational twisted descent. Its two cases come from changing a parabolic while retaining its Levi and from composing Levi embeddings. The formulation separates data fixed by the embeddings from data selected to perform Iwasawa integration. The relevant conditions are those of `SourceRestriction` and `LeviCoordinates.Nested`.

Work over a nonarchimedean local field of characteristic zero. Given a measured source Levi inclusion $M\to X$, the statement applies in either of the following situations.

* A new system of Levi coordinates for $M$ in $X$ has the same composite group scheme inclusion and the same map of twisted points.
* A second measured inclusion $N\to M$ is given, and a system of coordinates for $N$ in $X$ has the composite group scheme inclusion and composite map of twisted points.

In both situations `CanNormalizeChart` applies to the proposed coordinates $P$. For every compact subgroup $K$ such that every ambient rational point factors as $i(n)uk$ with $u$ in the chart radical and $k\in K$, it asks for a `SourceLevi` with the prescribed source spaces. Its parabolic is isomorphic to that of $P$ over the ambient group. The Levi inclusion into the ambient group, map of twisted points and radical subgroup agree with those of $P$, and the compact subgroup is $K$. The result includes the Iwasawa formula for the given source measures, the two character conditions and the comparison of neutral centralizer measures at common regular points, through `SourceRestriction`.

The compact factor and its factorization are inputs. The statement does not assert the existence of either the proposed coordinates or a compact factor common to several parabolics.
