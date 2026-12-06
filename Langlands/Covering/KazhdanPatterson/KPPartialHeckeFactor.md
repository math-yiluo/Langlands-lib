# Partial finite Hecke factors for spherical normalization

Multiplying a Hecke character by \( |\cdot|^t \) shifts the spectral parameter of each finite Tate factor by \(t\). The norm power is trivial on the integral units, so it preserves the conductor-zero condition. At a uniformizer it has value \(q_v^{-t}\), which combines with the spectral variable \(q_v^{-s}\) to give \(q_v^{-(s+t)}\).

Tate's global functional equation supplies a meromorphic continuation of the full finite Euler product and its nonzero value in a right half-plane. Dividing by the product of the excluded factors gives a meromorphic continuation of the partial product. In the half-plane the proof splits the convergent full product into the finite product and the product over its complement. The half-plane is independent of the finite set of excluded places.

`kpPartialSphericalFactor` chooses the meromorphic quotient \(L^S(s,\chi)/L^S(s+1,\chi)\). In the same half-plane it agrees with the product outside \(S\) of the finite Tate factors at zero divided by those at one for \(\chi|\cdot|^s\). This quotient supplies the finite Euler product used in the Kazhdan–Patterson spherical factor when \(\chi\) is the power-coroot Hecke character and \(s\) is the complex root exponent. [Kazhdan–Patterson, *Metaplectic forms*, §II.1, pp. 109–110](https://www.numdam.org/articles/10.1007/BF02698770/)
