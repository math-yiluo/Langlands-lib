# Constructing the skew trace gradient

`Langlands.Endoscopy.Tempered.pfaffianGradient` proves
`PfaffianGradientStatement` for the alternating sum $P$ in paired coordinates.

Each matrix entry is a continuous linear function. Finite products and sums
of these functions with constant coefficients are analytic. Hence $P$ is
strictly differentiable and $A\mapsto dP_A$ is continuous.

Represent a functional $l$ by the matrix $R_{ij}=l(E_{ji})$. Expansion in
matrix units gives $l(X)=\operatorname{tr}(RX)$. For skew $Y$, transposing
inside the trace gives $\operatorname{tr}(R^tY)=-\operatorname{tr}(RY)$.
Consequently $H(A)=(R-R^t)/2$ for $l=dP_A$ represents the differential on
skew directions, and its entries depend continuously on $A$. The skew
representative is unique. Indeed testing a skew difference $D$ against
$X-X^t$ gives $2\operatorname{tr}(DX)$, and the full trace pairing is
nondegenerate.

Differentiate $P(A+tY)$ at zero for skew $Y$. If $A$ is skew of rank at
least $2m$, `pfaffianLine` gives such a line with derivative one. Thus
$H(A)$ cannot vanish. For $\det g=1$, `pfaffianSum_laws` identifies this
function of $t$ with $P(g^tAg+t g^tYg)$. Cyclicity of trace and uniqueness
give $gH(g^tAg)g^t=H(A)$. Likewise, differentiating
$P(cA+tcY)=c^{m+1}P(A+tY)$ and cancelling the nonzero $c$ yields
$H(cA)=c^mH(A)$.
