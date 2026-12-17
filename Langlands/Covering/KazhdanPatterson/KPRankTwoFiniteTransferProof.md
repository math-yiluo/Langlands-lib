# Proof of finite transfer with common Haar ratios

`kpRankTwoMatchedTraceScale` calculates the scalar at a single place. The
centre degree is $\gcd(n,1)=1$ for rank two and twist zero, so the lift
constant is $|n|_v$. Cancelling it from the square of the absolute value in
`kpMatchedTraceScale` gives $|n|_v s_v$.

`kpRankTwoMatchedTraceScale_product` specializes the argument of
`kpMatchedTraceScale_product` using this calculation. At a tame finite place
$|n|_v=1$, so the finite product of the absolute values on the diagonal
adelic element $n$ reduces to the places of $V$. Its infinite product is
$n^{[K:\mathbf Q]}$ by summing the infinite multiplicities. This equals
`kpInfinitePowerScale` at rank two. The adelic product formula cancels these
absolute values and leaves precisely the product of the Haar ratios.

For `kpRankTwoFiniteTransfer`, each projected measure is Haar by the proper
surjective projection of the locally split cover. The ordinary measure is
Haar by transport through `kpLinearCompletionChart`. Choose the positive
`Measure.haarScalarFactor` comparing them at each place and apply the product
identity. Then specialize `kpRankTwoNormalizedTransfer` using the finite
completion's primitive root, its inverse Hilbert pairing and the kernel
character obtained from the global coefficients. This gives existence of the
unscaled match and the trace transfer for every match with the ratios just
chosen. No global spectral identity is used.
