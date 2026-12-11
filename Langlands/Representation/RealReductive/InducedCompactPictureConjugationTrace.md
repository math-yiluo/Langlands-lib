# The compact-picture trace on conjugates of the Levi slice

`ParabolicPair.leviNilradicalConjugation` sends \((k,z,u)\) to
\((ku)z(ku)^{-1}\). The scalar trace integrand at \((k,z,n)\) changes to
`ParabolicPair.inducedCompactPictureConjugationIntegrand` at \((k,z,u)\) when
\(n=z^{-1}uzu^{-1}\). The exponential and the trace of the inducing action only
depend on \(z\).

`ParabolicPair.exists_pos_hasTraceOn_inducedCompactPictureConjugationIntegrand`
applies this substitution to the finite-dimensional unitary compact-picture
trace. The product of probability Haar measure on \(K\), the Jacobian-weighted
Levi Haar measure and Haar measure on \(N\) maps to the unweighted product in
the original coordinates. The measure-preserving map transports absolute
integrability and the scalar integral. Fubini's theorem identifies that
integral with the iterated integral in the compact-picture trace formula.

`ParabolicPair.exists_pos_map_and_hasTraceOn_inducedCompactPictureConjugationIntegrand`
identifies the scalar in the trace by the forward Haar pushforward
\(\mu=c\,( (z,n,k)\mapsto znk)_*((\mu_L\times\mu_N)\times dk)\).
