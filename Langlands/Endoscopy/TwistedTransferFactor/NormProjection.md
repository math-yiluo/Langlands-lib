# A norm torus over the ground field

`NormProjectionStatement` asserts that for every torus $T$ over a field $F$ and every $F$-automorphism $\theta$ of $T$, there exist a torus $U$ and a morphism $p:T\to U$ over $F$ with $p\circ\theta=p$ such that pullback identifies the geometric characters of $U$ with the $\theta$-invariant characters of $T$.

For any separably closed extension $K/F$, `normPullback` sends a character of $U_K$ to its composite with $p_K$. The predicate `IsNormProjection` requires $U$ to be a torus and this pullback to satisfy [the invariant lattice condition](TorusQuotient.md) for every such $K$. There is no finite order requirement on $\theta$.

This is the ground-field construction behind the abstract norm of KS §3.2. Over a finite Galois splitting field of $T$, the invariant subgroup is a Galois stable free lattice of finite rank. [Realization of Galois lattices](../../GroupScheme/Torus/GaloisLatticeRealizationStatement.md) gives the target, and the lattice inclusion corresponds to a morphism by descent. Extension between splitting fields preserves the character lattices. The assertion concerns this projection and its character map. It makes no surjectivity assertion on $F$-points.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §§3.2–3.3 pp. 26–27, abstract norm and the torus quotient before (3.3.1).
