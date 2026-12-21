# The global comparison at a parameter

`HeckeCorollaryStatement` is the specialization step of Arthur, *The Endoscopic Classification of Representations*, Corollary 3.3.2, p. 144, and Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, pp. 93–94. The unitary equations here use v5 numbering. The comparison lemma is Lemma 4.3.2 in v5 and is cited by that number for the Memoirs edition in [*The Hodge conjecture and arithmetic quotients of complex balls*, Appendix A.1.5, (A.7)–(A.8), reference 59](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6812-11511_2016_Article_136.pdf#page=106).

For a system `B` on an adelic Hecke stage $X$, `B.Stabilizes I R L` requires admissible transfer and, for every $t\geq 0$, the trace expansion at finite levels, total stabilization against the stable forms $L_t^e$, and their inductive reductions. The proposition assumes the Hecke level, descent, transfer term, sum and comparison statements. In particular it is conditional on the inputs to stabilization. The identification of a system with the endoscopic data, coefficients and distributions of a given group is separate.

The resulting `B.Expansions` gives the invariant class decomposition $C_t$, stable level and class decompositions $R'_t,C'_t$ for each datum, the finite-level comparison and the automorphic support implication. For the ambient stage $Z$ of `P`, a map $q$ from the classes of $X$ to those of $Z$, and $\psi$ in `LinearParameters A N`, `B.Specializes` includes the identity

$$
 I_{\mathrm{disc},\psi,q}(f)
 =\sum_e \iota_e\,S^e_{\mathrm{disc},\psi,q\circ\zeta_e}(g_e).
$$

Here $I_{\mathrm{disc},\psi,q}$ is `P.form q C ψ`. The stable summand `B.contribution P q C' ψ e` uses the class map $\zeta_e$ of the transfer for $e$ and the same $t(\psi),c(\psi)$. It factors through the stable orbital evaluations. The identity holds for all matching tests, with finite support in $e$ for each test. At an admissible level $S$ it holds with the explicit sum over `B.active S`, requiring matching only there. The simultaneous class identities at every nonnegative radius are retained.

| Application | Map $q$ | Arthur | Mok v5 |
| --- | --- | --- | --- |
| Twisted general linear stage $Z$ | identity | (3.3.14) | (4.3.12)–(4.3.13) |
| Simple endoscopic stage $X$ | class map of $\xi$ | (3.3.15) | (4.3.16)–(4.3.17) |

In the second case the expansions are chosen before quantifying over $\xi$. In particular the same decompositions apply to both simple unitary embeddings. The conclusion makes no assumption of a local packet classification on $X$.

In the first case the additional hypotheses `P.Classifies M` and `AutomorphicAt` yield `P.Single`. Each class in the support comes from exactly one parameter. At $t(\psi)$, the coefficient of $c(\psi)$ is the coefficient of the unique automorphic family above it at the given level, or zero if there is none. This use of Arthur's Theorems 1.3.2–1.3.3 concerns the class label. To restrict a sum at a fixed $t$ to parameters with $t(\psi)=t$ also requires compatibility of the infinitesimal character with automorphic occurrence.
