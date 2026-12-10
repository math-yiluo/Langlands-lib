# The pair coefficient equation on ordered twisted products

`twistedPairTargetSection` reads a permuted section in the literal normalized product of the reversed twisted factors. It uses `exchangedVector` for the rank and block transport and `twistedPairSourceEquiv` for the ordered tensor model.

`leviJacquetPairCoefficient_halfPlane` applies over a \(p\)-adic field with a unitary additive character of conductor zero. The two inducing representations are irreducible, admissible, and generic, with specified scalar characters and nonzero standard Whittaker forms. Let \(v\) be the stabilized Jacquet value of a source section and \(v'\) the value of its image under the unnormalized weak intertwining integral for the signed block transposition in `IsIntertwiningIntegral`. For sufficiently large \(\operatorname{Re}(z)\), where \(z=s_0-s_1\), one has
\[
\omega_0(-1)^{-(n+1)} C(q^{-z})\,v'=v .
\]
Here \(n+1\) is the degree of the second factor and \(\omega_0\) is the scalar character of the first factor. The coefficient \(C\) uses the rectangular product of the additive Haar measure defining the transposition integral, the two Jacquet Haar measures used for \(v\) and \(v'\), and the specified Whittaker forms. The factor \(\omega_0(-1)^{-(n+1)}\) converts the signed integral to Shahidi's unsigned lift in (0.1)–(0.3) on printed p. 72 of *Fourier transforms of intertwining operators and Plancherel measures for GL(n)* (1984), as formalized on the balanced parameter line by `signedIntertwiningIntegral_to_shahidi`.

The proof uses the analytic stabilized source families for both orders of the pair. For a section supported in the open cell, an admissible truncation containing the support of the scalar integrand gives its full integral. The two-block coefficient equation therefore applies with these families. The rational presentation agrees with every map computing the intertwining integral by uniqueness. The graph transport to the ordered products and uniqueness of stabilization identify the two scalar values. The denominator of \(C(q^{-z})\) is nonzero on the half-plane specified by the local coefficient.
