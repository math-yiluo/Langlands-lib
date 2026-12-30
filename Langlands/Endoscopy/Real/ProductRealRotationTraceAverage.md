# Computing the product of two twisted traces

Assume connected real points, a compact Cartan, Haar measure on the norm-one slice and a continuous action of the negative component. Fix an oriented representative $\pi$ admitting a unitary lift $V$, and a nonzero vector $x$ in its space. For two smooth tests $f,k$, `traceKernel_integral` proves absolute convergence and

$$
\int \operatorname{tr}\bigl(\pi(g^{-1})\pi(k)\pi(\sigma(g))(\pi\circ\sigma)(f)\bigr)\,dg
= c_x T_V(f)T_V(k).
$$

Here $T_V$ is the negative component trace and $c_x$ is `diagonalSchurFactor`. The proof transports Haar measure to the full group by the norm-one slice isomorphism. The Hilbert coefficient characterization of discrete series gives square integrability for all vectors. The group is unimodular, and inversion preserves this Haar measure. The Schur factor agrees with the slice integral of the squared diagonal coefficient divided by $\lVert x\rVert^4$. It is nonzero because the continuous diagonal coefficient is nonzero at the identity.

Apply the [conjugation integral](RealSchurAverage.md) to the two negative component operators. Their traces are the prescribed twisted traces, and [cancellation](ProductRealRotationTraceKernel.md) removes both component operators from the integrand. Dividing by $c_x$ gives `traceAverage`, computed without selecting a lift. Its equality to `traceProduct` gives the [normalization criterion](ProductRealRotationTraceNormalization.md) using only ordinary operators on the right, provided some lift exists.
