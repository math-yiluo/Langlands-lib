# The transporter of an inner identification

In the notation of Kottwitz, *Stable trace formula: elliptic singular terms*
(1986), §6.2, pp. 381–382, take $J=G_0$, $x=\gamma_0$, $H=I_0$, $I=I_1$.
`SemisimpleDatum` uses connected reductive $J,G$ over a number field $F$,
an inner identification $\psi:J_{\bar F}\to G_{\bar F}$, and their derived
groups $P,D$, with $D$ simply connected. The hypotheses on the rational
reference point $x$ require its full centralizer in $J$ to be represented
by a connected reductive $H$, and its preimage in $P$ to be represented
by $I$. This formulation uses the centralizer hypotheses directly and
requires neither ellipticity nor a choice of quasi-split representative.

Let $B=\bar F\otimes_F\mathbb A_F$. For an adelic $\gamma$ conjugate to
$\psi(x)$ over $B$, `HasClass` asks for the class of the transporter in
coordinates compatible with $\psi$. Compatibility identifies the map
$I(B)\to D(B)$ after inclusion into $G(B)$ with the restriction of
$\psi$. `TransporterChart.HasClass` specifies the cocycle using a transporter
and lifts of the discrepancy. No choice of chart or lifts enters the data.

`InnerTransporterStatement` asserts that exactly one such class exists in
$H^1(F,I(B)/C)$, where $C$ is the diagonal subgroup commuting with all
of $I(B)$. It comes from $H^1$ of the image of $I(\bar F)$ in $I(B)/C$
if and only if the $D(\mathbb A_F)$-orbit of $\gamma$ meets $G(F)$.
This is the cohomological criterion before the map of §2.2.
