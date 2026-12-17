# Checking continuity on affine charts

`Langlands.IndSchemePresentation.geometricContinuity` proves
`GeometricContinuityStatement`. Fix a natural transformation $\alpha:F\to G$
and an open $U$ in $G(K)$. It suffices to check its inverse image at each
stage $X_n$ of $F$.

Choose an affine open chart $j:\operatorname{Spec} A\to X_n$ around the
image of a rational point. The chart defines an element of $F(A)$. Its
image under $\alpha_A$ comes by exhaustion from some
$z:\operatorname{Spec} A\to Y_m$ at a stage of $G$. On $Y_m(K)$ the
inverse image of $U$ is cut out by an open $W\subseteq |Y_m|$.
`open_on_chart` shows that $z^{-1}(W)$ cuts out exactly the required set
of rational points on the chart. Indeed, full faithfulness of `algSpec`
expresses every rational point on the chart by an algebra map $A\to K$.
Naturality of both stage maps and of $\alpha$ then identifies its image
with the one computed via $z$.

The chart sends $z^{-1}(W)$ to an open of $|X_n|$. A rational point
whose image lies there lifts through $j$ because the spectrum of a field
has a single point. Injectivity of the open immersion on underlying
spaces puts the lift in $z^{-1}(W)$. This constructs the required open
neighborhood at each rational point of the inverse image. Applying
continuity to the identity transformation in both directions gives
equality of the two topologies on $F(K)$.
