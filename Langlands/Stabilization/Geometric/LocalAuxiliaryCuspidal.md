# Cuspidality of stable orbital classes by induction

In the proof of Proposition 3.1 in §3 of James Arthur, *A stable trace
formula III. Proof of the main theorems*, pp. 34 and 38–39, vanishing on
properly induced distributions gives cuspidality. This module derives a
criterion for the auxiliary stable orbital classes of `LocalAuxiliaryHeight`.
The family `L` specifies the Levi subgroups being tested. To obtain full
cuspidality one must include every proper Levi in this family.

For a height `H` write \(u_b\) for the stable orbital class on slice \(b\)
of \(u\in H.\mathrm{orbital}\). Write \(r_k\) for the stable constant term
`(L k).restrict laws`. The submodule `AuxiliaryHeight.cuspidal` is the
intersection of the kernels of \(u\mapsto r_k(u_b)\) over \(k,b\).
`mem_cuspidal_iff_regular` tests this condition at points of each Levi
which are also regular in the ambient group. The constant term there is
ambient evaluation. On the slice of the point this recovers the value of
\(u\), and on every other slice it vanishes by `eval_slice`. Separation of
stable orbital classes on the common regular set proves the converse.

Assume `StableFibres` for each Levi. Then `mem_cuspidal_iff_induced`
identifies the same condition with
\[
   \sum_b^{\mathrm{fin}} (r_k^*\delta)(u_b)=0
   \quad\text{for every } k \text{ and every }
   \delta\in\mathrm{stableGeom}(V_k).
\]
For a cuspidal class each summand vanishes. For the reverse implication
it suffices to use regular evaluations as \(\delta\). Their membership in
the geometric subspace follows from finite orbit representatives on the
Jordan fibre and `eval_mem_geometricAt`. For these distributions the sum
has at most one nonzero term by `induced_regular_value`, so the equation
recovers exactly the regular vanishing criterion.
