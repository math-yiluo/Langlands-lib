# Construction of the orbital model

`Langlands.Ngo.Counting.integralModel` proves [`IntegralModelStatement`](IntegralModel.md). It implements the change of representative and the common volume in Ngô, [*Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Publ. Math. IHÉS 111 (2010), proof of Proposition 8.2.5, pp. 145–146.

The equation `g⁻¹ σ(g) = j` implies `j σ(g⁻¹) = g⁻¹`. Apply [`twistedLocus`](TwistedLocusProof.md) with `b = g⁻¹`, the element denoted by \(g_\xi\) on p. 145. The rational locus therefore uses the endpoint `b⁻¹ • x = g • x`. The stabilizer isomorphism from this calculation agrees pointwise with the given topological isomorphism `E` since the underlying group elements both equal `g a g⁻¹`. Consequently the projection `ρ` produced there satisfies `ρ (E a) = φ a`, with `a` viewed in the geometric stabilizer.

Write \(L\) for the kernel of the restriction of \(\varphi\) to the original rational stabilizer. The helper `kernel_map` gives \(E^{-1}(\ker\rho)=L\) and then uses surjectivity to get \(E(L)=\ker\rho\). Openness and compactness pass to the image by the homeomorphism. The formula for the pushforward measure on this open kernel gives
\[
  (E_*dt)(\ker\rho)=dt(L).
\]
The transported measure retains the Haar property and right invariance. Its compatibility with the ambient and quotient measures is a hypothesis.

The integral subgroup preserves `U` by restriction. Apply [`unitTransversal`](UnitTransversalProof.md) using the finite skeleton hypothesis and the range and equivariance conclusions of `twistedLocus`. Its finite transversal together with the preceding data gives the claimed model.
