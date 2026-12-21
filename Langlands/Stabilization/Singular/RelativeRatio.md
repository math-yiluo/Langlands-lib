# The singular elliptic ratio

`RelativeRatioStatement` isolates the exact sequence and numerical step of R. Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.6, pp. 394–395, between (9.6.4) and (9.6.5). The Kottwitz group uses §4.6, p. 379. The formula for the dual-centre factor is that of *Stable trace formula: cuspidal tempered terms* (1984), §4.1, p. 623 and §5, p. 625.

Let $i:I\to G$ be a morphism of connected reductive groups over a number field. Assume that $\pi_1(i)$ is surjective, that the quotient of dual centres has no nonzero Galois-invariant cocharacters and that both dual-centre Hasse kernels are finite. The latter two finiteness assumptions are available in `TorusTargetHasseDuality`. Write
$$
P_J=\pi_0(Z(\widehat J)^\Gamma),\qquad
S_J=\ker^1(F,Z(\widehat J)),\qquad
\tau_1(J)=|P_J|/|S_J|.
$$
`relativeTamagawa` applies `Coefficient.tauOne` to the actual Galois module $\pi_1(J)$. Its localization kernel is definitionally `DualCentreSha`, with the standard place embeddings. The formula concerns this rational number. An identification with an adelic volume requires a Tamagawa number theorem.

The statement asserts finiteness of the fixed points of the quotient of centres and bijectivity of their map to components. It asserts finiteness of $P_G,P_I$ and $\mathfrak K=\mathfrak K(I/F)$ and the exact sequence
$$
1\longrightarrow P_G\xrightarrow{j}P_I\xrightarrow{q}\mathfrak K
\xrightarrow{\delta} S_G\xrightarrow{i^\vee} S_I.
$$
The first two maps must induce `fixedInclusion` and `fixedProjection` on representatives, and `HasBoundary` must characterize the graph of $\delta$. The last map is `dualCentreShaMap`. There is no surjectivity assertion at $S_I$. The numerical conclusion is
$$
\frac{|\operatorname{coker}(S_G\to S_I)|}{|\mathfrak K|}=\frac{\tau_1(G)}{\tau_1(I)}.
$$
This formulation isolates the dual-centre calculation for the rational centralizer or its quasi-split counterpart. It does not deduce the hypotheses from a given semisimple element or compare the two centralizers.
