# Detecting a cuspidal summand subject to one scalar constraint

`kpSignedAmbientTest` takes the sum of two `kpAmbientTest` operators, giving the second an arbitrary complex coefficient. Both terms use the same finite test. This construction allows a scalar condition on the archimedean correlations to be imposed before the finite tests vary.

Write \(A\) for the integrated action on the chosen cuspidal closure, \(Q\) for its joint spherical projection and \(T\) for the finite test product there. Suppose \(Q\ne 0\). Let \(F(\phi)\) be any scalar assigned to each kernel, for instance the value of a linear functional on the corresponding correlation. Assume there are kernels \(\psi_n\) and scalars \(c_n\) such that
\[
 c_n F(\psi_n)=1,\qquad c_n A(\operatorname{correlation}(\psi_n))\longrightarrow 0
\]
in operator norm. Then `exists_kpAmbientTest_signed` gives kernels \(\phi,\chi\), a scalar \(a\) and finite tests with nonzero compressed trace and \(F(\phi)+aF(\chi)=0\). The hypotheses on the sequence need verification for a specific orbital functional.

The proof uses `kpLinearSphericalTest_traceClass` to fix the trace-class factor \(TQ\). The remaining weighted correlation followed by \(Q\) tends to zero in norm, hence strongly with eventually bounded norms. Trace cyclicity and `operatorTrace_comp_tendsto_of_strong` give convergence of the weighted compressed traces to zero. Start with a nonvanishing trace from `exists_kpAmbientTest_compression_trace_ne_zero` and add the correction with \(\chi=\psi_n\) and \(a=-F(\phi)c_n\). Trace linearity shows that the corrected trace converges to the original nonzero value, while the scalar cancels for every index.
