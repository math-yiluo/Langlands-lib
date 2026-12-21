# Summing the endoscopic contributions

Arthur, *The Endoscopic Classification of Representations*, §3.3, pp. 141–143, uses the same sum in two ways. In Lemma 3.3.1(a) he subtracts the sum over proper data from the invariant distribution. In part (b) he compares the sum over all elliptic data with the invariant distribution. `HeckeSumStatement` concerns the expansion of the sum in either use, before comparison with a separate expansion of the invariant distribution.

## Transfer systems

A `HeckeSystem X E` assigns to each index $e$ an auxiliary group with its Hecke data, matching maps and a complex coefficient. At an excluded set $S$ the sum uses `active S`, a finite set of indices. This allows the full index set $E$ to be infinite. In the endoscopic application $e$ ranges over the relevant elliptic data and the coefficient is $\iota(G,G')$. The algebraic statement permits any coefficients. The specification of the elliptic data and the coefficient formula belong to stabilization.

`Admissible` requires local lifting, the transfer hypotheses of `HeckeMatching.AtLevel` for active data, and vanishing of the transferred orbital evaluations for all other data on this level. These inputs come from the Endoscopy programme. The separate condition `SymmetricTransfer` requires representatives in locally symmetric Hecke spaces as used in §3.4, p. 146. It is independent of the hypotheses of `HeckeSumStatement`.

`Matching` constrains only the representatives for active indices. Given a linear form $I$ on the ambient group and forms $L_e$ on the auxiliary groups, `Total I L` means that, for each $S$ containing the initial set and every $f$ at that level,
$$
 I(f)=\sum_{e\in\mathrm{active}(S)}\iota_e L_e(g_e)
$$
for any matching family of tests $g_e$. The $g_e$ here may lie anywhere in the full auxiliary spaces.

## Expansion of the sum

Assume `HeckeLevelsStatement`, `HeckeDescentStatement`, and `HeckeTermStatement`. For an admissible system, assume closure of the ambient levels under spherical convolution, `Total I L`, and stable level and global expansions of every $L_e$. Then every ambient level test admits simultaneous matching representatives at that same level for all indices. The inactive indices admit zero representatives.

The statement also gives level and global expansions of $I$ with all the properties of `ExpandsAt` and `Expands`. Their coefficients have two further descriptions.

* `LevelIdentity` is the sum (3.3.7) for every family of matching level representatives. Each term uses the corresponding fibre of the transfer of families outside $S$.
* `ClassIdentity` is the sum for arbitrary matching representatives, with coefficients grouped by any map $q$ out of the ambient set of compatible classes. The identity map gives the fibres in (3.3.6). Taking a quotient by an equivalence relation and pulling that quotient back to every auxiliary group gives (3.3.8)–(3.3.10).

The reason is that the finitely many level expansions given by `HeckeTermStatement` can be added with their scalar coefficients. The finite union of their support bounds works at a fixed level. `HeckeDescentStatement` then gives global components and uniform support on each Hecke type, and summation over fibres commutes with the finite weighted sum.
