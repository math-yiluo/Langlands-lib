# Averaging on finite central fibers

For an open continuous surjective homomorphism \(q:E\to G\) with finite kernel \(Z\), `CoverInduced.exists_average` constructs a Schwartz–Bruhat function \(b\) from a test \(f\) by
\[
 b(qx)=|Z|^{-1}\sum_{z\in Z} f(zx).
\]
Right multiplication permutes the indices when the chosen lift changes. Local constancy descends through the open map and the support is contained in the compact image of the topological support of \(f\). By `integral_average`, the integral of \(b\) for the image measure is the integral of \(f\) upstairs. This uses only the finite average identity, integrability, measurability and left invariance, so it also applies to the indicator integrands below.

For a subgroup \(P\), `subProj` restricts the map to \(q^{-1}P\to P\). It preserves surjectivity and continuity. `orbital_average` assumes centrality of \(Z\) and compares the double integral of the identity-twist orbital kernel on the inverse images of \(P,K\) with that on \(P,K\) for the two image measures. Use an open set \(Q\subseteq P\) and a continuous real weight on \(P\), both pulled back upstairs. At fixed \(k\), centrality gives
\[
 k^{-1}(zp)k=z(k^{-1}pk).
\]
Thus averaging the parabolic integrand gives precisely the integrand for \(b\). The indicator and weight are constant on each fiber. Integrability follows from the compact support of the conjugated test on the closed parabolic. Finally `continuous_twistedOrbitalKernel` gives measurability for changing the outer variable by the restricted projection on \(K\).
