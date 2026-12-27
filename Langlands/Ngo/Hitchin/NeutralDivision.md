# Neutral reduction and tame evaluation

`NeutralDivisionStatement` concerns a smooth affine commutative group scheme $H$ over a Henselian local ring $R$ with algebraically closed residue field $k$. Write $D$ for the kernel of the map from $H(R)$ to the component group of $H_k$. For every natural number $n$ invertible in $R$, the $n$th power map on $D$ is surjective.

Suppose $F$ is a finite extension of $k((t))$ with tame coordinates and a generator acting by rotation, and $s$ acts on a free abelian group $M$ with a period invertible in $k$. Every group homomorphism from $H(R)$ to the group of $F$-valued torus points on $M$ equivariant for $s$ and the generator sends $D$ into `tameNeutral`. This means that all character values are integral units and the character of their residues kills the torsion of $M/(s-1)M$.

This is an auxiliary criterion for the local comparison used in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.10.3 and §5.5, pp. 72–73 and 98–99. In the application $R=k[[t]]$ and the homomorphism evaluates sections along one tame sheet. The criterion separates the consequence of neutral reduction from the geometry defining that evaluation. The module states the criterion.
