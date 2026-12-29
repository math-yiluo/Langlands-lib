# Compactness in the quasisplit inner comparison

`RealSingleGeometryStatement` gives the geometric part of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, IX.7.5, pp. 1110–1111,
including the analogue of the compactness argument after IX.7.4(2), p. 1108.
It concerns a proper Levi and one relevant elliptic datum of IX.6.11, p. 1100.

`RealSingle` places the ordinary `RealComponent` and the first integral
`RealIntegralDatum` over the same input `C`. The ordinary compact integral
`integral` uses `RealIntegralNode.onTest` on the chosen representative and
the distribution obtained by dual transfer. This retains the measure and
weighted normalization of IX.5.13. Write $F,B,Q$ for the three `RealFirst`
maps, in order compact theta, compact rational theta and rational theta.
The corresponding transferred ordinary maps are `compactTheta`,
`compactRational`, `rationalTheta`. They use the ordinary compact recursion,
relation IX.5.12(2) and the identity diagonal. The rational map uses the
compact rational input at the top, which represents the compact inclusion.
Write $\Delta c,\Delta b,\Delta q$ for the differences, first minus transferred.

`OrbitalData` and `ThetaData` collect the two alternatives in
`RealFirstComparisonStatement`. At the principal datum they use the defining
identifications. Otherwise they use the stable expansions and intermediate
transfer identifications. The orbital calculation also takes duality at the
bottom and MW V.1.13 extended to almost compact inputs above the bottom.
The rational calculation compares the outer maps on interior Levis and
identifies the top term with $Q(f)$. In particular it does not impose the
top rational comparison. For every regular stable $\delta$ in `regular`,
with stable orbital evaluation `eval δ`, IX.7.5(1) and (2) give
\[
 cI^E(M',\delta,f)-cI(\operatorname{transfer}(\delta),f)
    = \operatorname{eval}_\delta(\Delta c(f)),\qquad
 \Delta c(f)=\Delta b(f)+\Delta q(f).
\]

Assume the ordinary support bound on weighted integrals and the indicated
compact integral results. `Matches` transfers escape from compact sets on
$M'$ to escape from prescribed compact sets on the ordinary Levi. Escape
means that the distributional support misses the twisted conjugacy saturation
of the set. `Detects` is the stable support recognition hypothesis on the
subspace `fin` of finite types, using regular tests. Assuming the differences
$\Delta c(f)$ belong to `fin`, they belong to `compact`, the specified subspace
of compact classes. Finally $F=\mathrm{compactTheta}$ implies equality of the
compact integrals for every such $\delta$, the implication from the compact
part of IX.6.11(A) to (B).
