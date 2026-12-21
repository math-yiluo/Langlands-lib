# Finite levels of the global Hecke module

`Langlands.Stabilization.Global.HeckeLevelsStatement` concerns the direct limit in Arthur, *The Endoscopic Classification of Representations*, §3.3, p. 139, with the uniformity in Hecke type used on pp. 129 and 140. It uses the [adelic Hecke module](Hecke.md) in left coordinates on a triplet. All sets of places below list only finite places. The archimedean places are implicitly included among the displayed places.

Let $D$ be Hecke data for an affine group scheme over a number field in `Type`, and let $L_v$ be open subgroups at the finite places. Write $K^S$ for `CanonicalSelectedTrace.outside L S`, the group of adeles trivial at infinity and on $S$, with coordinates in $L_v$ at every other place. The sole extra hypothesis `D.CompatibleLevels L` says that for some finite $S_0$ the finite projection of $K^{S_0}$ is contained in the compact open group $K_f$ of $D$. This holds, for instance, for $K_f=\prod_v L_v$ in product coordinates. The statement does not require the factors to be hyperspecial.

Writing $\mathcal H_S$ for `D.atLevel L S`, the assertions are as follows.

* The subspaces $\mathcal H_S$ increase with $S$.
* For every bound $b$ and prescribed finite set $V$, there is a finite $S\supseteq V$ such that for **every** finite $T\supseteq S$, the finite projection of $K^T$ is contained in the open subgroup of $b$ and every test in `D.space` satisfying `D.HasBound b` belongs to $\mathcal H_T$.
* The supremum of the level spaces is `D.space`. Intersecting each level space with `D.symmetric σ` gives a family whose supremum is `D.symmetric σ`, for every family of continuous local automorphisms. The identity family gives `D.space` itself.

The uniform version is a consequence of compactness. Inside the compact finite factor $K_f$, the elements outside a given open subgroup form a compact set. Every such element has a nonidentity coordinate at some finite place. A finite subcover by the conditions of having a nonidentity coordinate supplies the extra places to adjoin to $S_0\cup V$. This explains why the same level can be used for all functions of a fixed bound. The assertion about symmetry uses the local condition of Arthur §3.4, p. 146, without assuming that a local symmetry preserves every chosen level.
