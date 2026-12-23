# Prescribing p-adic elliptic transfers with stable integrals fixed

Fix a p-adic field $F$, a Haar measure on $\mathrm{SL}_2(F)$ and a Schwartz–Bruhat test $f_0$ on the group. Take a finite family of nonsquares $d_i$ representing distinct square classes. On each norm-one torus $T_i$ choose a Haar measure, and for each $i$ fix a nontrivial additive character $\psi_i$ of $F$ and a pinning parameter $t_i\in F^\times$. The factors use the residue-normalized absolute value and the quadratic Tate value `padicLambda` at the self-dual additive measure.

`SameEllipticIntegrals` means equality of the geometric stable integrals on **every** regular elliptic fibre in the quadratic model, including extensions outside the family. It quantifies over the splitting fields used in `Geometric` (algebraically closed Galois extensions), non-norm representatives and compatible quotient measures, with the same ambient measure for both tests.

For a prescribed family $g_i\in\mathcal S(T_i)$, `exists_simultaneous_padicTransfers_iff` gives the equivalence of the following conditions.

* Some group test $f$ has the same elliptic stable integrals as $f_0$ and satisfies both the ordinary orbital transfer identities for all $g_i$ and the root-cover identities for their images under `genuineEquiv`.
* Every $g_i$ is invariant under inversion.

The orbital formulas use any given non-norm representatives and compatible regular quotient measures for the family. The necessity follows from uniqueness of the smooth extension of the ordinary transfer and its invariance under inversion. Conversely `padicTransfer_prescribe` applies `simultaneousTransfer_prescribe` with the nonzero Tate values. The resulting $f-f_0$ lies in the span of diagonal conjugation differences. The [stable integral comparison](EllipticStability.md) applies on each elliptic fibre. The ordinary and root-cover identities follow from `transfers_iff_eq_padicTransfer` and `transfersRoot_iff_eq_padicTransfer`.

This simultaneous image result is derived from the [single-torus p-adic calculation](PadicTransfer.md) in the normalization discussed there, based on Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*, (2.5.1) and Example 3.37.
