# Uniform right translation in two charts

`MixedTranslation F q e` is a two-chart version of `Tempered.MixedChart`. Here $Y$ is a topological space with an $F$-vector space structure over a field with a topology, $G$ is a group with a topology, and $q,e$ are open partial homeomorphisms from $Y$ to $G$ with zero in their sources and both sending zero to one. The test uses $q$ and the translating element uses $e$.

For every compact $L\subseteq Y$ and neighborhood $U$ of zero in $Y$, the condition requires neighborhoods $D$ of one in $G$ and $V$ of zero in $F$. For $s\in V\setminus\{0\}$ and $z\in L$, the increment $sz$ lies in the source of $e$. If either $h$ or $h e(sz)$ belongs to $D$, both belong to the target of $q$, and for some $u\in U$ one has
$$q^{-1}(h e(sz))=q^{-1}(h)+sz+su.$$

`TwistedMixedStatement` assumes a nontrivially normed field, a normed space, a topological group, the stated conditions at zero and strict derivative zero for
$$(v,w)\longmapsto q^{-1}(q(v)e(w))-(v+w)$$
at $(0,0)$. It concludes `MixedTranslation F q e`. This is the uniform estimate needed to apply the differential conclusion of `TwistedCoordinatesStatement` to a compact set of translating directions. Comparing increments $w$ and zero at the same first coordinate makes the error small relative to the increment alone.
