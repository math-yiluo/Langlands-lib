# Matrix coordinates for central directions

`CentralMatrixCoordinatesStatement` is an internal coordinate estimate for the central directions invisible to the adjoint representation.

Let $n$ be the complex dimension of the complexification of the ambient real algebra. There exist complex-valued real linear functions $\varphi_{ij}$ on the algebra and linear forms $\mu_j$ on the complex Lie algebra whose restrictions separate the points of the Lie algebra center. For each ambient element $a$, the complex linear extension of $X\mapsto\varphi_{ij}(aX)$ takes the value $\varphi_{ij}(a)\mu_j(Z)$ on every central $Z$. For each unit $g$ and column $j$ some row $i$ satisfies
$$
1\le n\,|\varphi_{ji}(g^{-1})|\,|\varphi_{ij}(g)|.
$$
The intended coordinates are entries of the complexified left regular representation in a simultaneous eigenbasis for central Lie algebra elements. The lower bound comes from the diagonal of the inverse matrix times the matrix.
