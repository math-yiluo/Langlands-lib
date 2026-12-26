# Modified correction at a point of a twisted Levi

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.5(1), pp. 194–196, modifies the correction family in II.1.2(2), p. 186. The sum is an input to the recursion of vol. 2, VIII.1.9, pp. 954–955. This module specializes the weighted correction and limit constructions to the measured point model of `TwistedPerturbation`.

For the given Jordan decomposition, `modifiedFamily` uses `Weighted.modifiedRho` with the centralizer roots, rank-one tests and unipotent element from `ArthurCorrection` and the Jordan data. `Weighted.correctionFamily` evaluates the root product at half the imaginary parameter, with root bases \(|\chi_\alpha(t)-\chi_\alpha(t)^{-1}|_F\) in the residue normalization. `level` uses `TraceFormula.Local.ArthurData.perturbedJ` with the source character and quotient measure. It extends by zero outside the finite Levi index.

`TwistedSingularStatement` identifies `Weighted.correctedSum` with the indexed sum of the same perturbed integrals multiplied by `leviCorrection` for the modified family. `modifiedValue` specializes `Weighted.correctedLimit` to the approach to the identity off the root walls. The approach filter is nontrivial by the point model.

`Converges` requires eventual integrability of the densities for each test and existence of the scalar limits. These are analytic inputs from the local weighted integral theory and the weighted comparison in II.1.5. Under these hypotheses there is a unique complex linear form \(J_p\) with those values and
\[
J_p((b\circ H_{\widetilde G})f)=
b(H_{\widetilde G}(j(p)))\,J_p(f)
\]
for every height multiplier \(b\). The height uses invariant rational characters with the chosen origin, as in II.1.6–7. This is the pointwise multiplier identity used for height recursion. No extension by linearity in the orbit variable or identification of arbitrary rank-one data with canonical data is asserted.

Finally for each raw test, one compact Levi set controls vanishing of `modifiedValue` outside its twisted conjugates, uniformly over all the specified point and correction data. This part needs no general convergence hypothesis because there every intermediate integral is eventually zero.
