# Proof of nonvanishing by Weyl integration

Choose the normalization \(N\) from `Q.IsKernel`. The coefficient in
ordinary Weyl integration is
\[
 c(x)=\frac{N.b(x)}{N.a}\,|D^{\mathfrak h}(x)|_F^{1/2}.
\]
`RegularProof.regular` gives local constancy at the regular point
\(z\) and invariance of the toral scale under conjugation of the
centralizer. Together with invariance of the Lie discriminant, this
makes \(c\) constant on every regular rational orbit.

Choose a compact open neighbourhood of \(z\) inside the given
neighbourhood where \(c=c(z)\). Let \(f\) be its characteristic
function. On any regular orbit meeting its support, the coefficient
in Weyl integration is \(c(z)\). On every other regular orbit the
orbital integral is zero by `OrbitalRows.J_zero`, and it vanishes by
definition on nonregular points. Thus the whole Weyl sum has integrand
\(J_Q(x,f)c(z)\).

Apply the assumed constant-coefficient formula to this sum and pull
\(c(z)\) out of the integral. The result equals the ambient integral
of \(f\), which is the positive, finite self-dual Haar volume of the
compact open set. The integrated row value must therefore be nonzero.
