# Main and proper traces in the comparison

The expansion just after Arthur, *The Endoscopic Classification of Representations*, Corollary 3.3.2, p. 145, describes the invariant side of (3.3.14) and (3.3.15). In §3.4, (3.4.8), p. 149, only the main term remains after exclusion of the proper terms. For the unitary version see Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, (4.3.4) and (4.3.13)–(4.3.17), pp. 92–94. The numbering here is v5, with the comparison lemma cross-referenced to the Memoirs edition in `HeckeCorollary`.

`HeckeSplitStatement` gives the expansion at an admissible level $S$ for **any** radius $t$ and image class $c$, including labels whose occurrence is still in question. It assumes the fixed-radius, joint trace, ordinary trace, level and global discrete trace statements. `HeckeLevi` uses `Spectral.ProperFamily` to index proper rational Levi images with the prescribed parabolics and transports. `ProperInputs` supplies the results used to construct the induced actions, transfers and standard intertwining operators. A reference label initializes `ProperFamily.terms`. For every joint label, `NormalizedDiscrete.selected` replaces the selection by that label's own isotypic parts.

The trace formula inputs in `H.AtRadius J t I` are the twist character agreement, absolute bounds on the traces of the main and proper compressions, the normalized fixed-radius formula for $I$, the joint spherical eigenrelations and finite support after projection to outside families on each test. The level and global Hecke expansions of $I$ are also hypotheses.

Write $T$ for the set of pairs at level $S$ having radius $t$ whose class maps to $c$ by $q$. On each test $f$ at this level, `H.Comparison` states the joint sum formula and the splitting

$$
 I_{\mathrm{disc},t,c,q}(f)=M(f)+
 \sum_{j=(L,w)} d_j \sum_{a\in T} \mathrm{proper}_j(f,a).
$$

Here the left side is `X.component q C c` on the included test, $M$ is the sum of `H.main` over $T$, and $d_j$ is `LeviDatum.coefficient` for the regular class. Each trace uses the normalized height-frequency integral at height zero, with absolute summability over $T$ for the main and each proper series. `H.EmptyProper` asserts that no part is selected in the relevant proper induced spaces. Under that condition the proper sum vanishes. The statement leaves the exclusion of those parts to the induction on smaller groups.

For an ordinary group with trivial split height and ordinary normalization, suppose the same joint data occur in `D : HeckeDiscrete X`, with `D.Covers q t c` and trace class on the global fibre. Then a unique global linear form satisfies `D.IsTrace`, `D.AtLevels` and the displayed comparison with its own restriction as $M$. In particular $M$ is the trace of the canonical integrated action compressed to the global discrete fibre. The proper terms play no role in defining this trace.

For any `B.ClassIdentity q C C'`, the same main plus proper sum equals the endoscopic sum on matching tests. With `t = P.t ψ`, `c = P.c ψ`, `C` and `C'` evaluated at $t$, and the class identity from `B.Specializes`, the invariant form is `P.form q C ψ` with the full radius-indexed decomposition as argument. The stable forms are `B.contribution P q C' ψ e` with the radius-indexed stable decompositions. Thus $q$ can be the identity for the twisted group or the chosen embedding for the simple group, including either of Mok's embeddings.
