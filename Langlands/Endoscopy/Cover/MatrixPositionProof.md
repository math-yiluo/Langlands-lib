# Proof of the classical cocycle formula for covered torus maps

`matrixPosition` takes the two χ-embeddings witnessing the classical third
cocycle and obtains their coordinates by `ComparisonMatricesStatement`.
The self-centralization hypothesis in `RelativeSectionsStatement` follows
from the ambient dual splitting. An element of the kernel of the Weil
projection has the form $(y,1)$. If it centralizes $J$, then $y$ centralizes
the image of $j$, since every torus character has analytic coordinates.
The centralizer condition for the splitting puts $y$ in that image.

Take the section ratio $k$ at the identity conjugators. The labels cancel
in the twisted cocycle laws, making $z=ku_0/r$ a continuous ordinary
cocycle. To identify its values, project the equation for $k$ to the matrix
coordinate. The matrix comparison with $r_1=u_0^{-1}$ gives the same
endoscopic section as the product of $j((r_G/r_H)c\,u_0^{-1})$ and the
ambient section. Cancel the ambient section and use the injectivity of $j$
to identify $k$ with $(r_G/r_H)c\,u_0^{-1}$ in character coordinates. The
hypothesis that $r$ has character coordinates $r_G/r_H$ now identifies $z$
with $c$.

For independent conjugators $a,b$, move the boundary for $b/a$ past the
two torus parameters by commutativity. The uniqueness of the relative
character for all these ratios follows from the double-cover instance of
`RelativeSectionsStatement`.
