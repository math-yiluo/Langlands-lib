# Summable traces from compact-model kernels

`kpRapidTrace E F` is the complex submodule of operator-norm continuous fields `S` on `E` acting on a complex Hilbert space `F` with trace-class values and the following rapid decay. For every natural `q`, there is a nonnegative `C` such that for all `x` and all bounded operators `A`,

\[
 |\operatorname{tr}(A S(x))| \leq \|A\| C (1+\|x\|)^{-q}.
\]

Linearity of the trace on the trace class gives closure under finite linear combinations. `kpRapidTrace_of_model` puts products `P(x) Q(x)*` in this space when both operators come from `SchwartzModelKernel` on a compact Borel probability space, using the same fibre action. As in `SchwartzModelKernel.rapid`, either the compact space or the Hilbert fibre is second countable and the continuous linear fibre map is assumed to give a Hilbert–Schmidt operator for each smooth test vanishing outside the designated compact set. The proof applies the Hilbert–Schmidt trace pairing estimate, taking the full power of decay from `P` and the uniform bound from `Q`.

For pairwise orthogonal complete separable subspaces `W i` of `F`, compress `S(x)` to `W i` and multiply on the left by `B i x`. Assume weak measurability almost everywhere on each block and one nonnegative almost everywhere bound `b x` on the operator norms, with exceptional sets allowed to depend on `i`. If `E` has a second countable Borel topology and `b x (1 + ‖x‖)⁻ᑫ` is integrable for some `q`, `KPTraceSummable.of_rapid` gives almost everywhere trace class, integrability of each trace and summability over `i` of the integrals of absolute traces. It applies `KPTraceField.traceSummable` with the matching order of decay.

`KPTraceSummable.of_rapid_polynomial` specializes this internal criterion to additive Haar measure on a finite-dimensional real normed space. A uniform bound by `b (1 + ‖x‖)ᵖ` with `b ≥ 0` suffices by choosing `q` larger than the dimension plus `p`. These estimates concern the analytic convergence of the traces and assume the given operator models and multiplier bounds.
