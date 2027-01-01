# Compact cutoffs of the ordinary character integral

Let $H=R.\mathrm{zeroGroup}$ with Haar measure $\mu$. Use the connected real points hypothesis and a compact Cartan, so that $H$ identifies with the full group. Fix an oriented class $X$ with representative $\pi$, an action $\alpha$ of the two signs with $\alpha(-1)$ continuous, and a smooth test $k$ with trivial split character. Write $K_k(g,y)$ for `characterKernel` in `ProductRealRotationTraceSmoothing` and $d_x$ for `diagonalSchurFactor` at a vector $x$ of $\pi$.

For a compact set $C\subseteq H$, `cutoffCharacter` is the function
$$
 b_C(y)=\frac{1}{d_x}\int_C K_k(g,y)\,d\mu(g).
$$
Lean uses total division. The continuity and finite cutoff identities hold for all vectors. In the convergence and density statements involving the trace average, one uses a nonzero vector and a unitary lift $V$ of $\pi$ to the semidirect product, so `traceKernel_integral` gives $d_x\ne 0$.

Joint continuity of the kernel gives continuity of $b_C$ by integration over a compact set. For a second test $f$, the product $f(y)K_k(g,y)$ is integrable on $C\times H$ since it is continuous and vanishes there outside the product of $C$ with the compact support of the restriction of $f$. Fubini and `traceKernel_character` therefore give `slicePairing_cutoffCharacter`,
$$
 \int_H f(y)b_C(y)\,d\mu(y)
 =\frac{1}{d_x}\int_C \mathrm{traceKernel}(f,k,g)\,d\mu(g).
$$

For any compact exhaustion the right side converges to `traceAverage` on $(f,k)$ by integrability of the operator kernel. By `traceAverage_eq` this is a product of two negative component traces and hence equals the average on $(k,f)$. This proves `tendsto_slicePairing_cutoffCharacter`. Trace separation gives a test of nonzero negative trace for $V$ and linearity rescales it to trace one. With any such $k$, `tendsto_orientedTrace_cutoffCharacter` gives convergence to the negative trace of $f$ itself.

If $H$ is compact, taking $C=H$ gives the trace average on all tests directly, proving `hasSliceDensity_traceAverage_of_compact`. Choosing $x\ne 0$ by irreducibility and $k$ of trace one gives `exists_continuous_orientedTrace_of_compact`, a continuous function representing the negative component trace with absolutely integrable test products. For a noncompact group the convergence proved here is convergence of pairings with smooth tests. It does not imply existence of a locally integrable limit or identify its values on the elliptic locus.
