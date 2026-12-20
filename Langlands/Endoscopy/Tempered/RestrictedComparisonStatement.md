# A common scalar from the restricted sum

`Langlands.Endoscopy.Tempered.RestrictedComparisonStatement` extracts a weak local relation **conditional on a global sum, product formulas, transfer, independence and local nonvanishing**. It does not construct a globalization or establish the sum. The two sides at the distinguished place are the intertwining distribution and an endoscopic stable distribution evaluated on transfers. A characterization of the packet on the source group is unnecessary for this extraction.

## Inputs

Let $X$ index the terms before isolation. A `LocalPair` consists of source and target tests, a matching relation, and two complex functions, the operator value $A$ on source tests and the stable value $B$ on target tests. Linearity is unnecessary. `RestrictedComparison` supplies these data at the distinguished place $u$ and a finite set $S$ of other finite places. The source test space at each place is common to all $x\in X$. The target may depend on $x$.

* `Summed` requires $\sum_{x\in X}(E_x(z)-R_x(z))=0$ for every admissible global test with its transfer data $z\in Z$.
* `Transfers` requires a match for each source test separately at every retained finite place and for every $x$.
* `Factors` requires simultaneous realization. For any $f$, transfers $g_x$, auxiliary tests $p_v$, transfers $q_{v,x}$ and archimedean test $t$, some $z\in Z$ must satisfy, for all $x$,

$$
\begin{aligned}
 R_x(z)&=A_{u,x}(f)\prod_{v\in S}A_{v,x}(p_v)\ H_x(t),\\
 E_x(z)&=B_{u,x}(g_x)\prod_{v\in S}B_{v,x}(q_{v,x})\ H_x(t).
\end{aligned}
$$

Here $H_x$ is `arch x`. In the application one needs common archimedean factors and spherical factors equal to one outside the retained places. The requirement concerns values, so one may use fixed choices of transfers if stable values are independent of the choices. Both formulas must use the same measures, parameter, lifts and transfer normalizations throughout the variation of the tests.

Assume the $H_x$ are linearly independent. Fix $x$ and assume that $A_{v,x}$ has a nonzero value at each $v\in S\cup\{u\}$. Then there exists $e\in\mathbb C^\times$ with $B_{u,x}(g)=e A_{u,x}(f)$ for **every** matching pair $(f,g)$. No nonvanishing of transferred factors is imposed. Arthur (6.4.4) and Mok (7.4.9) write the constant in the opposite direction. Detection at $u$ permits the direction in Appendix D.2 before determining the scalar.

## Scope of the restricted input

In Arthur §6.4, after descent, the global parameter belongs to the family (6.3.12) obtained using Proposition 6.3.1. The local induction is below degree $N$ and the formal global induction is below $N$ in that family (p. 330). For (6.4.1), (6.4.2) sums over elliptic components using Lemmas 5.4.3–4. Arthur also invokes Corollary 4.5.2 and Lemma 5.4.4 for (4.5.11–12). The displayed (6.4.2) prints the elliptic range. Any use for further components requires a sum actually covering them. The common archimedean factors in Lemma 6.4.1 use the minimal parabolic case.

Mok uses the family (7.4.4) from Proposition 7.3.1. Proposition 7.4.1 gives (7.4.5) over elliptic components in case (1) via Propositions 6.4.4–5, and (7.4.6) over **all** components in cases (2) and (3) via Corollary 5.7.5. Remark 7.4.2 makes the latter distinction essential since the elliptic set there is empty. Proposition 7.4.3 treats a spherical parameter for an unramified extension, with a singleton in the case worked out. The lemma takes the actual indexing set as input and supplies no argument for components outside that set.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, §6.4, pp. 330–333, (6.4.1–4) and Lemma 6.4.1, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §7.4, pp. 202–204, (7.4.4–9), Propositions 7.4.1 and 7.4.3 and Remark 7.4.2, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§D.2 and D.4, pp. 181–182 and 188–189, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
