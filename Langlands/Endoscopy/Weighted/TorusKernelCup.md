# The logarithmic cup on a kernel torus

This calculation links `TorusLogCup` and `TorusPeriodProjection` to the exponential cup of `LocalDuality`. Write $\pi:W\to\Gamma$ and $\rho:W\to G$ for the action maps. In the splitting field application $G$ is a finite Galois group. The algebraic calculation works for any such groups.

`KernelEvaluation` requires agreement of period evaluation with contraction on pure tensors. Here $a$ maps tensors of coefficients and lattice vectors to points of the kernel torus, $j$ embeds the kernel in the geometric complex and $u$ maps coefficients to the value group. Tensor induction extends this compatibility to all tensors.

Suppose the cocycle $c$ on the kernel torus comes from the tensor cocycle $z$ after pullback to $W$. Its image in the complex has point component $1$. For $w,v\in W$, the tensor cocycle equation gives
$$
\rho(w)z(\rho(v)) = z(\rho(wv))-z(\rho(w)).
$$
The image under $a$ therefore equals $\pi(w)c(\pi(v))$ in multiplicative notation. `cup` uses this equality and the contraction formula to identify the logarithmic cup with the inflated evaluation cup, pointwise.

`InflationInvariant` specifies the phase of the character of second cohomology on inflated coefficient cocycles. Under this hypothesis, surjectivity of $\rho$ and the logarithmic lift conditions, `hasCupValue` projects the period by `PeriodProjection.exists_boundary`, uses `evaluation_cycle` to form the coefficient class and applies the phase identity. It gives the local exponential cup formula for the kernel character of the tensor class. The existence of a compatible invariant is a separate assumption.
