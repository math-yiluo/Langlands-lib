# Detecting positive cuspidal rank on the discrete locus

`DiscreteDetectionStatement` isolates the implication used by `TemperedSystem.detect`. Fix a family `allows` of `SignOccurrence`s, a natural number `rank` on representation labels, and `tests X hx hd` of type `X.DerivativeTests` for every allowed discrete occurrence. Under the two inputs below, each such occurrence of positive rank has `(tests X hx hd).Positive`. The tests may depend on both proofs. One can take `allows` and `rank` from a `TemperedSupport`. The sign formula, the residual multiset in `SplitsAt`, and closure under the packet operations play no role in this implication.

The statement is a conditional reduction of the last step in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, [arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §5.2, pp. 99–101, using the argument on p. 176 for Corollary C.4.5. The conventions and inputs come from pp. 165–167 (Appendix C.1, Theorem C.1.3 and Definition C.2.1), pp. 169–171 (Lemma C.3.1 and the opening of C.4), and pp. 172–175 (Proposition C.4.1 and Theorem C.4.3). The PDF is `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

## The first constituent

`CuspidalJacquet` uses irreducible labels. `GLRep` ranges over general linear groups of positive degree and `Cusp` indexes unitary supercuspidals $\rho$, with positive degree $d$, Weil class `base` and twist $\rho|\det|_E^x$ for every real $x$. `central` records $s$ in the central character $\chi_u|\cdot|_E^s$, so `central_twist` requires $s=dx$. `Rep` includes irreducibles of the different classical groups, including possibly nonunitary residual constituents. Each `Spectrum.Irr G` embeds there by `label`. `source X` is the image of the old representation at the chosen packet occurrence. This uses the packet label without identifying packet positions or passing to outer orbits.

Write $m_\pi(\tau,\sigma)$ for `jacquet π (τ,σ)`, the natural multiplicity in the normalized Jacquet sum $\mu^*(\pi)$ with the degree-zero term omitted. Write $i_\rho(\sigma,\pi)$ for `induce ρ σ π`, the multiplicity in normalized induction $\rho\rtimes\sigma$. Both are supplied finite sums. The convention is $\delta_P^{-1/2}$ for Jacquet and $\delta_P^{1/2}$ for induction. In even orthogonal applications the labels and parabolics must implement the full orthogonal conventions on pp. 165–167.

The first input requires that every allowed discrete $X$ of positive rank have `HasFirst`, namely some $\rho,x,\sigma$ with $m_\pi(\rho|\det|_E^x,\sigma)>0$. This is exactly the first constituent needed from a proper ordered cuspidal support. The input includes the passage from the chosen rank to such a constituent, including any split torus or small-rank cases in the family. No identification of rank zero with supercuspidality is assumed.

## Comparisons at each allowed discrete occurrence

The second input supplies `CuspidalJacquet.Comparisons` for the chosen tests. The derivative itself is defined by selecting the GL coordinate as in C.2.1. At every residual label $\sigma$ its complex coefficient is

$$
D_{\rho,x}(\pi)(\sigma)=m_\pi(\rho|\det|_E^x,\sigma).
$$

`jordanMultiset` takes the full expanded parameter, retaining both halves of the paired part. It pairs each base from `baseSupport` of a realized summand with that summand's Arthur dimension after exchange, the original Deligne length. The tensor presentations in `WeilDecomposition` give one base per summand. The multiset keeps repetitions across summands.

* `tempered` requires the weak Casselman inequalities, $s(\tau)\geq 0$ at every positive Jacquet coefficient of $\pi$.
* `lift` is the constituent consequence of Frobenius reciprocity at $x=0$. A nonzero derivative supplies some $\sigma$ for which both $m_\pi(\rho,\sigma)$ and $i_\rho(\sigma,\pi)$ are positive. It makes no assertion about inducing from an arbitrary Jacquet subquotient.
* `coarsen` takes consecutive terms $(\rho,\sigma)$ at exponent zero and $(\tau,\delta)$ for $\sigma$ to a term $(\upsilon,\delta)$ for $\pi$ with central exponent $s(\rho)+s(\tau)$. This is the part of transitivity and GL central character comparison needed to check every residual inequality.
* `induction` uses the residual Casselman inequalities as the tempered criterion. When they hold and $i_\rho(\sigma,\pi)>0$, the Jordan multiset contains the two length-one blocks for the Weil class of $\rho$ and its conjugate dual, counted with multiplicity. This retains the tempered induction compatibility used on p. 176.
* `support` places any positive exponent with nonzero derivative somewhere in an infinitesimal weight string over the given base. `HasWeight` means $2x=n-1-2t$ for some block of length $n$ and $0\leq t<n$. This input concerns the weights in §5.3, p. 101. It allows an interior weight and requires a comparison with cuspidal support beyond the cardinality assertion in `SplitsAt`.
* `missing` is the vanishing implication from C.4.3 for a conjugate-self-dual base at $x>0$ with integral $2x+1$. It concerns absence of the exact block of that length. The restriction reflects the hypotheses on pp. 170–171.
* `lower` and `remove` require `Computes` at matching base and length $2x+1$, respectively above two and at two. This is equality of the chosen `PacketDerivative.D` at the old label, extended by zero along the target embedding, with $D_{\rho,x}(\pi)$ on **all** residual labels. In particular it includes support in the target label space. The discrete parameter has multiplicity one, so the order is one and no factorial changes these coefficients.

The statement leaves the construction and interpretation of the multiplicities, the first constituent and all these comparisons as hypotheses. The supplied tests already carry the packet identities and parametrization hypotheses of `PacketDerivative`. No proof of those identities, general tempered packet descent or classification is included here.
