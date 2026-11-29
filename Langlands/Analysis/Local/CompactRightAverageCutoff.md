# Restricting truncated integrals using the support of a right average

Let \(G\) be a topological group and \(H\) a compact space, both second countable and Hausdorff, with their Borel σ-algebras. Let \(\nu\) be an s-finite measure on \(G\) that is finite on compact sets and \(\mu\) a probability measure on \(H\). A continuous map \(t\colon H\to G\) defines the right translations \(g\mapsto g\,t(k)\) for \(k\in H\). Assume each of these translations preserves \(\nu\) and has each of two compact cutoffs \(C\) and \(D\) as its own preimage. Let \(f\) be a continuous complex-valued function on \(G\). Continuity of \(t\) makes \((g,k)\mapsto f(g\,t(k))\) jointly continuous, and Fubini on each cutoff identifies the integral of the right average \(g\mapsto\int_H f(g\,t(k))\,d\mu(k)\) with the integral of \(f\).

If the average vanishes at every point outside \(D\), the integral of \(f\) over \(C\) agrees with its integral over \(C\cap D\), and the norm of this integral is bounded by the integral of \(\lvert f\rvert\) over \(D\). Increasing \(C\) to contain \(D\) therefore gives stabilization.

`compactRightAverageCutoff` proves `CompactRightAverageCutoffStatement`, whose hypotheses are the ones above, including continuity of \(t\); without the probability normalization the conclusion fails, for instance for the zero measure on the parameter space. The use of a support estimate in the truncation identity is in Harish-Chandra, *Harmonic analysis on reductive \(p\)-adic groups*, Part VIII §3, printed p. 100, equation (1), with normalized Haar measure. The support estimate itself is Part VIII §8, Theorem 20.

`RightAverageCutoffProperty` gives the underlying proposition before the additional typeclass hypotheses of `CompactRightAverageCutoffStatement` are imposed.
