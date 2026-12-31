# Geometric evaluation of the restricted root product

`GeometricTermsStatement` expresses the second factor of `GeometricDatum.Terms.relativeTerms` at a match as a product of χ-values computed from absolute roots. For a realized diagram, absolute roots lifting the chosen indivisible orbit representatives exist. Every such system of lifts gives the same product, even after changing the torus point over a fixed quotient point and conjugating the dual representative by the dual torus.

The diagram itself is independent of the [torus correspondence](../TransferFactor/ToralRelativeStatements.md). `Diagram.Realizes`, `Terms` and `GeometricTermsStatement` use a geometric datum with this correspondence, and the root comparison uses its dual chart.

## Restriction

Work over a nonarchimedean local field $F$ of characteristic zero. Take a [geometric datum](GeometricDatum.md) and a matching pair $p=(\gamma_1,\delta)$. A `Diagram` specifies $t$ on the pinned torus and geometric conjugators exhibiting the match between $\delta$ and the projection of $\gamma_1$. It identifies an $F$-group $T$ with the neutral component of the twisted centralizer of $\delta$ in a regular model. The map $j$ from $T_{\bar F}$ to the pinned torus has composite into $G_{\bar F}$ given by the centralizer inclusion followed by the change of coordinates in `square`. This square uses the source conjugator from the matching equation.

Identify the coefficient field of the [restricted roots](RestrictedRoots.md) with $\bar F$ and their lattice with $X^*(T_{\bar F})$, compatibly with Galois action. Then `restrict` sends the index $i$ to $r_i=j^*\alpha_i$ in these coordinates. The conditions `Realizes` require the following.

* The root set consists exactly of the $r_i$ which are not twice any restriction.
* The type-two flag of such a root records whether $2r_i$ occurs among the restrictions.
* For every $i$ over this set the two coordinates of $r_i$ are the [root and coroot norms](DualChart.md) at $t$ and at the dual chart point $s$.

## Evaluation

`Terms` supplies these diagrams and realizations at all matches, together with χ-data. For each Galois orbit $O$ of indivisible restrictions choose $i(O)$ over its representative $r_O$. Replace $t$ by any $t'$ with $\xi(t')=\xi(t)$ and $s$ by $s'$ obtained through conjugation of $j_G(s)L.\mathrm{twist}$ by $j_G(v)$. Then
$$
\Delta_{II}(p)=\prod_O\chi_{r_O}(z_O),\qquad
z_O=\operatorname{rootArgument}\bigl(b(r_O),N\alpha_{i(O)}^\vee(s'),N\alpha_{i(O)}(t'),a(r_O)\bigr).
$$
Here the geometric root norm is transported to the coefficient field and the arguments are units. The case distinction is that of [ChiOrbit](ChiOrbit.md). This is a conditional computation. `Terms` also takes the splitting terms for I and pairing cycles for III as inputs and passes them through to [RelativeTerms](Absolute.md). The statement does not construct the diagrams or those cohomological data.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §1.3 pp. 15–16 for restricted roots and orbit norms, §3.3 pp. 27–29 for matching diagrams, §4.3 pp. 35–37 for the second factor and its root arguments.
- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §§2.2 and 2.5 for a-data and χ-data on the root fields.
