# Exponential coordinates and the half-sum on a multipliable wall

This internal criterion relates the plane and center model to the unnormalized quotient integral of AGIKMS, arXiv 2410.13504v3, Appendix A.6, p. 151. The application has representative one. It uses the `RootBases.rootVolume` convention at unit scale. No existence of compatible basis data or group identities for a particular root is asserted.

`Frame w` specifies orthonormal real bases on the plane $\mathbb C$ and the line $\mathbb R$, and an ordering of the inversion basis by their disjoint union. In particular the inversion space has real dimension three. Given the ambient root bases and target lift, `linear` takes the product basis to this ordering. `rep` exponentiates its image in the reverse space and `quotient` takes the quotient class. Haar measure for the product basis is product Lebesgue measure. Transport by the linear equivalence and invariance of basis Haar measure under reindexing prove `volume_quotient` directly from the exponential definition of the quotient measure.

`Factors` requires the inverse exponential representative times the lift representative to have the prescribed compact, split and unipotent factors, with the inverse compact Levi factor acting by the phase of weight $m$. Here the exponential coordinates are `coordinates reflection`, with the plane doubled after the angle-dependent reflection. `Factors.angleChart` composes `reflection_volume` with `volume_quotient`, giving the measured angle chart when the half-sum on the chart vector is two. `exists_angle` shows that this parametrization covers the quotient using angles strictly between zero and $\pi$. For desired coordinates $(z,t)$ take $v=z/2$, choose an angle of cotangent $t/(1+|v|^2)$ and apply the inverse reflection to $v$. Thus the chart height computation gives `Factors.heightAlong` everywhere.

For the return quotient, `Dilates` asks that conjugation by the split element at $H$ act on the representatives as $(z,t)\mapsto(ez,e^2t)$. The planar and central Haar scaling laws together give the pushforward multiplier $e^{-4}$. `Dilates.difference` compares this with the conjugation multiplier in `MeasureLaw` for the basis quotient measure. Cancellation is justified by evaluating on the compact image of a closed unit ball, which has positive finite measure. Injectivity of the real exponential gives

$$
 \rho_Q(w^{-1}H)-\rho_P(H)=-4.
$$

This is the difference used in `Refines.rho_of_difference` to recover the two half-sums along a wall line.
