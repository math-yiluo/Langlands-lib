# Power maps on a proper group fibre

`ProperGroupPowersStatement` concerns the power calculation in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§7.4.3–7.4.4, p. 118. It treats a proper connected smooth group $G$ of dimension $d$ over a separably closed field of prime characteristic different from $\ell$. It assumes there exists a degree-two class whose $d$-th cup power is nonzero. This is the geometric input to the exterior presentation in `GroupCupExteriorStatement`.

For $n\ne 0$, take the $n$-th power of the identity in the group of maps from $G$ to $G$ with pointwise multiplication. In a commutative group this is multiplication by $n$. In degree $i$, the assertion is that its ordinary pullback is precomposition by the scalar $n^i$ pulled back from the point. For every endomorphism $v$ of the compact homology complex, being the normalized push for this power map is equivalent to $H^{-i}(v)$ acting by $n^i$ for every $i$. The scalar belongs to $\overline{\mathbf Q}_\ell$, including when $n$ is divisible by the characteristic.

The formulation uses the perfect pairing on a geometric point. It asserts neither a decomposition over a varying base nor an identification of degree one with the inverse limit of torsion points.
