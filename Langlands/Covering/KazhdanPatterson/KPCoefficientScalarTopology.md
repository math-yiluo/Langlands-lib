# The topology of the scalar powers and coefficients in the centre

Let $F$ be a nonarchimedean local field, $r>0$ and $n$ nonzero in $F$. Suppose the finite discrete abelian coefficient group $A$ has exponent dividing $n$, and the central cocycle agrees with the prescribed torus pairing on the diagonal subgroup. Give the cover the topology of local splitting data. `KPCoefficientScalarTopologyStatement` asserts that `coefficientScalarPower`, sending $(a,z)$ to the coefficient $a$ times the section at $z^n I_r$, is continuous, open and proper onto its range. These properties allow the comparison of Haar measures on the image and the source.

The proof `kpCoefficientScalarTopology` uses the homomorphism constructed in `KPTraceLocalCentre`. Its restriction to the second factor lifts the continuous scalar power map. The local power-map property on $F^\times$ and the exponent bound on the central kernel imply continuity of this lift. The first factor is discrete.

The projection from the centre to $F^\times$ is continuous and locally injective by the local covering property and injectivity of the scalar embedding. Composing with it gives $(a,z)\mapsto z^n$, an open map. Thus the original homomorphism is open. Its kernel is contained in $A\times\mu_n(F)$, a finite set. The continuous open surjection onto the range is therefore proper.
