# Choosing the torus level and normalizing the orbital integral

Write $v$ for the multiplicative valuation, $K=\mathrm{GL}_2(\mathcal O)$, and $D$ for the binary chart. The unit sphere $\mathcal O^\times$ is compact by the embedding of the units into the field and compactness of the valuation ring. `Chart.exists_level` intersects this sphere with the preimage of the prescribed open subgroup and the open kernel of $\chi$. It gives an open subgroup $U$ of the units. The level on the orthogonal side is its image under the open embedding supplied by the chart.

Let $d=[\mathcal O^\times:U]$. The relative index stays the same under an injective homomorphism. Thus `Haar.relIndex_mul_measure` gives
\[
 D.\mathrm{volume}=d\,\mathrm{vol}_H(D(U)).
\]
For all sufficiently small $t\ne0$, the coset $P=tU$ satisfies `SmallShell`. Indeed the image of $U$ in the field contains a ball around $1$. Once $v(t)$ is sufficiently small, every unit $u$ with $v(u-1)\le v(t)$ belongs to that ball. The coset is compact and open by translation.

On $v(s)<1$, the valuation of $(1-s)(1-s^{-1})$ is $v(s^{-1})$. Hence the root factor is $|s^{-1}|^{1/2}$ there, and by inversion it has the constant value $r=\mathrm{factor}(t)$ on $P\cup P^{-1}$. The normalized torus indicator and its reflection have disjoint supports. Their average is already inversion invariant, so averaging its values once more leaves the value $1/(2\,\mathrm{vol}_H(D(U)))$ on that union and zero off it.

The triangular test from `BinaryCompactTest` may be scaled by any complex number. `regular_of_values` uses `BinaryGL.orbit_integral` from `BinaryOrbitGeometry` with the scalar
\[
 z=\frac{d}{2r\,\mu(K)}.
\]
Multiplying by the nonzero connected compact volume reduces the regular equalities to the index formula above. The factor of two here comes from reflection averaging. The choice of root discriminant and the corresponding measure convention are those of `BinaryRealization`.
