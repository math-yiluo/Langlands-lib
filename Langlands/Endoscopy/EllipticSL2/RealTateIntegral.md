# Real elliptic transfer and the cohomological orbital integral

Let $d<0$, $E=\mathbf R[\eta]$ with $\eta^2=d$, and let $z=r+b\eta$ have norm one, with $b\ne0$. For a complex embedding $\tau$ of $E$, `Geometric.realTateIntegral` uses `StableOrbit.kappaOrbitalIntegral` on the geometric orbit of $M_d(z)$. Its weight pairs the transporter invariant with the nonidentity fixed point of the dual torus by the real cyclic formula. The two rational orbits carry the measures of `OrbitMeasures`, based at $M_d(z)$ and the scaled representative for any nonnorm $u$.

The [relative invariant](OrbitalInvariant.md) at a matching matrix $\delta$ is the norm boundary of $\delta_{12}/b$ (one-based matrix indices). The [real boundary formula](../LocalDuality/RealBoundary.md) gives a unique pairing value, the sign of this ratio. `readsClassSign_iff_orbitalClass` extends this to every transporter. By `Geometric.kappa_sum` the weighted integral is consequently

$$I^\kappa_z(f)=O_{M_d(z)}(f)-O_{\operatorname{scaled}(z,u)}(f).$$

`realTateIntegral_eq` proves the identity and `realTateIntegral_change` gives independence of $\tau$. This is the real counterpart of the [nonarchimedean computation](TateIntegral.md).

For the ordinary transfer relation the regular value of the transferred function must equal $\operatorname{sgn}(t)\,\mathrm{baseFactor}(|\cdot|,L,z) I^\kappa_z(f)$, and this condition suffices. For $L^2=\mathrm{normWeight}_d(-1)$ the same criterion holds for its genuine lift, and for the auxiliary comparison with the stated χ-data and parameter cancellation identity. These equivalences use the [transfer relations](Transfer.md) derived from Kaletha, *Covers of reductive groups and functoriality*, Proposition 4.5.1, Remark 4.5.2 and §4.7.

For smooth compactly supported tests, compatible quotient measures and additive parameter $a\ne0$, `realTransfer_eq_realTateIntegral` gives the [normalized transfer](RealNormalizedTransfer.md) at pinning scale $t$ as

$$\operatorname{sgn}(t)\operatorname{sgn}(a)\,2i\sqrt{-d}\, b\,I^\kappa_z(f).$$

The lecture factor multiplies the same integral at $t=1$. These identities specialize Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, pp. 58–59, Example 3.4, (3.5.1), Proposition 3.28 and Example 3.37, by substituting the integral identity in `realTransfer_explicit` and `realTransfer_lecture`.
