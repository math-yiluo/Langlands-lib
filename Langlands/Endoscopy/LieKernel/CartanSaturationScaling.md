# Scaling the parameters of a Cartan saturation

Write $d=\dim L$, $t=\dim T$ and use the residue-normalized absolute value. The square scaling `scaled a B` is the image $a^2 B$ in $T$. For $a\ne 0$ and an $F$-linear Lie automorphism $g$ fixing the centre pointwise, `sat_pullback` gives
$$
a^2g(x)\in\operatorname{sat}(B)\quad\Longleftrightarrow\quad x\in\operatorname{sat}(a^{-2}B).
$$
Composition and inversion preserve the condition on the centre, and scalar multiplication commutes with the automorphisms.

If $B$ is regular at level $\delta$, `Regular.scaled` shows that $a^2 B$ is regular at level $|a|^{d-t}\delta$. Scalar multiplication by a nonzero scalar is open and preserves the adjoint kernel. A nonzero discriminant splits $L$ into the kernel and range of the adjoint. On that range, the determinant for $cx$ equals the determinant for $x$ multiplied by $c^{\operatorname{rank}(\operatorname{ad}x)}$. Substituting $c=a^2$ and taking the square root of the absolute value gives the stated exponent by rank-nullity.

The second factor in the bound scales by `volume_scaled` as $\nu(a^2B)=|a|^{2t}\nu(B)$. More generally `volume_equiv` gives the image volume under a linear equivalence as the absolute determinant times the original volume. It writes the image as a preimage under the inverse measurable equivalence and uses the Haar change of variables. This works for arbitrary sets, which is useful for intersections with saturations whose measurability is unspecified.
