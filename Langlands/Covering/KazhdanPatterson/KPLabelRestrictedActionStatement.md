# Restricted covering operators with a label projection

`KPLabelRestrictedActionStatement` relates the labelled automorphic operators of `KPLabelManifoldTestStatement` to the action on the full covering quotient. This internal identity uses the genuine label space from `KPDiscreteLabelSpace`, the restricted product of tests from `KPFiniteLevelKernel` and the infinite operator from `KPGenuineArchKernel`.

Take the trace cover data for positive rank $r+1$, twist $c$ and degree $n$ over a number field $K$. Write $\Gamma$ for the pure archimedean subgroup. The map `kpPureArchimedeanInl` is the inclusion $i$ of the coefficient group $A=\mu_n(K)$ into $\Gamma$, obtained by restricting the codomain of the cocycle inclusion since the adelic projection is trivial there. Choose a finite-dimensional Lie group model of $\Gamma$ and a left Haar measure $m$ with Borel measurable structure.

For each smooth compactly supported $s$ on $\Gamma$, there is a smooth compactly supported $b$ given by
$$
 b(x)=\frac{1}{|A|}\sum_{a\in A}\varepsilon(a)
   \int_\Gamma \overline{s(y)}s(y i(a)x)\,dm(y),
 \qquad b(i(a)x)=\varepsilon(a)^{-1} b(x).
$$
The following identity must hold for this same $b$ in every finite right-invariant quotient measure. Choose any family of subspaces, real labelling and label $t$, and let $M$ be the closed sum selected by `kpLabelSpace`, which also requires genuineness and discrete occurrence. Suppose the restricted action on $M$ is jointly continuous at infinity. Use a group map $j$ into the adelic cover, a subgroup $U$ of its domain, local group maps into the domain and Haar measures as in `kpFiniteTests`. Assume norm preservation on $M$ and continuity of local orbits both on $M$ and on the full space. For any family of Schwartz–Bruhat tests and any list of local indices, denote the integrated product on the two spaces by $F_M,F$. Write $P_{U,M},P_U$ for their fixed-space projections, $P_M$ for projection onto the label, $L_M(s)$ for the restricted infinite action integrated against $s$, and $A(b)$ for the full infinite action integrated against $b$.

Then extension by zero from $M$ sends
$$
 F_M L_M(s)^* L_M(s) P_{U,M}
 \quad\text{to}\quad F A(b)P_U P_M.
$$
The formula is motivated by the action of the averaged autocorrelation on genuine representations and the fact that an inclusion intertwining unitary actions transports both the integrated actions and fixed-space projections. It does not assume trace class or a trace formula.
