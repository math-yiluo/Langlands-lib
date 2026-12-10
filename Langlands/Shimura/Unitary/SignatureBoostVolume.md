# Flat volume in rectangular coordinates

The rectangular action of a matrix \(g\) satisfying \(g^*Jg=J\) preserves
additive Haar measure on the space of rectangular complex matrices. The
theorem `measurePreserving_signatureBoostAction` uses the Borel
\(\sigma\)-algebra of that finite-dimensional real vector space.

The proof first shows that
\(\omega(U,V)=\operatorname{Im}\operatorname{tr}(U^*V)\) is nondegenerate.
Testing against \(iU\) gives \(\operatorname{tr}(U^*U)\), which is real and
vanishes only for \(U=0\). The derivative \(D\) preserves \(\omega\) by
`signatureBoostTraceForm_fderiv_action`. In a real basis with pairing matrix
\(\Omega\), this is \(D^{\mathsf T}\Omega D=\Omega\). Taking determinants
and cancelling \(\det\Omega\) gives \(|\det D|=1\).

The action by \(g^{-1}\) is the inverse homeomorphism. The proof applies the
finite-dimensional change-of-variables theorem on the whole rectangular
matrix space. The Jacobian density is one and the image is the whole space,
so the pushforward of the additive Haar measure equals the original measure.
