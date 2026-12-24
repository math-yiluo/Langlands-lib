# Cutting a stable fibre into rational support sets

Arthur, *A stable trace formula III*, §3, pp. 30–31, distinguishes the basis over the stable class $d_v$ from the part over a rational class $c_v$ in (3.3)–(3.4). `GermCentreCutStatement` gives a distributional support calculation for the ordinary diagonal term. It uses the source space and `GermCentre` of the nonarchimedean weighted theory. The calculation allows the source twist throughout, so it applies in particular at the identity twist.

Let $M$ be a source over a nonarchimedean local field of characteristic zero and let $D$ be a germ centre. Its stable semisimple fibre $S$ comes with finite orbit data and finite dimensionality of the local test quotient. Write $J(O)$ for `overSemisimple` of $O$, formed by adjoining commuting unipotent parts. Suppose that a clopen union $U$ of rational orbits satisfies

$$J(O)=J(S)\cap U.$$

This is a hypothesis on the whole Jordan fibre. The statement does not construct a separating clopen for a given rational class. Let $L$ be the regular filter at $D$, $K$ its restriction to the regular points in $U$, and $P$ the transpose of the cutoff on the test quotient.

* `D.distributions` equals the geometric dual for $L$. `sourceOver M O` equals both the geometric dual for $K$ and the image of `D.distributions` under $P$.
* Every set of regular indices detecting vanishing for $L$ also detects vanishing for $K$.
* The canonical ordinary projection `D.ordinary` satisfies `IsGerm` for $L$. For any such representative $g$, the composite $P\circ g$ satisfies `IsGerm` for $K$. Eventually along $K$, $g$ itself takes ordinary evaluations into `sourceOver M O` and $P$ fixes these values.

In particular the restriction on regular rows works for every test at once in the last assertion. The conclusion concerns the diagonal term only and assumes no weighted identity.
