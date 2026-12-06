# Smooth invariant cutoffs on the Harris norm-one group

`harrisNormOneLeftInvariantCutoff D C j` takes values in $[0,1]$ on the group
$G_1=\{g\in G(\mathbb R):|\nu(g)|=1\}$. Its complex-valued inclusion satisfies
`IsSmoothOnNormOne`, and each cutoff is continuous and compactly supported.
The cutoffs are invariant under left multiplication by normalized elements of
$K_\infty$. At each point their values are eventually one.

The construction uses `twistTraceForm` from `HarrisArchimedeanCentralizerCompact`.
Write $q(x)=\operatorname{tr}_{\mathbb R}(L_{\tau(x)x})$ for that form, with
$\tau$ the positive twisted involution and $L_y$ left multiplication by $y$.
In real linear coordinates this is the diagonal of a bilinear map, hence smooth.
A real smooth bump at zero with radii $j+1$ and $j+2$ gives the cutoff by
composition with $q$. The sublevel $q\le r$ is the projection of the compact
homogeneous level $q(x)+t^2=r$. Its inverse image under the closed matrix
embedding `isClosedEmbedding_pointMatrices_normOne` contains the support in
$G_1$ and is compact. A normalized element $k$ of $K_\infty$ satisfies
$\tau(k)k=1$, so $\tau(kx)kx=\tau(x)x$ and the cutoff is invariant.
