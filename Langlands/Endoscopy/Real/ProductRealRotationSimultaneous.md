# Simultaneous ordinary and twisted comparisons

Let $m>0$. Use a stable source $J,L$ for the chamber $C$ and the model chart $E$ of signs $z$ in degree $2(m+1)$. At the twisted target fix a complex chart of signs $t$ realizing $\delta$ at compact coordinates $u$ with distinct eigenvalues. For each auxiliary sign vector $r$ fix any character $\eta_r$ of the diagram-fixed torus cohomology.

`Chamber.shiftedWeight` is the natural weight $b$ obtained from the weights of $C$ in chamber order by subtracting `torusRho`. The stable source condition gives $b=\operatorname{stableWeight}(w)-\operatorname{torusRho}(m)$ for the descending positive list $w$, so $b$ vanishes on the exchanged plane.

`Chamber.FactoredComparison` tests a function $V$ on the auxiliary signs. It uses a single common frame at $J,L$ with root `orientedRoot E`. For each $r$ and each section at $r$, the related sum with the splitting cycle of this frame and character $\eta_r$ must attain $V(r)$ in the sense of `EllipticClifford.FactoredValue`. The target chart, transporters and lifts in that condition may vary. `StableSource.factoredComparison_iff` reduces the entire condition to the block expressions. In the reverse direction take the common frame supplied by the stable source once, then apply `CommonFrame.factoredValue_iff` separately for every section.

## Two unknown arrays

Assume the discrete matching, oriented spectrum, rotation model, Cartan, measure and presentation hypotheses of `Frame.alternatingPacket_iff`. In particular the Cartan subgroup is preconnected and the measure is Haar on `R.zeroGroup`. Write $\Omega$ for the special occurrence quotient of the chosen blocks, $[r]$ for the projection of a sign vector by `toRotationDual` and `supportComponent`, and $X$ for an oriented class.

`Frame.simultaneousComparison_iff` treats the complex coefficients $c(X,i)$ and values $v(X)$ as simultaneous unknowns. Impose both conditions below.

* At every strong ordinary rotation, invariant based at $J$, compatible lift $y$ and $i\in\Omega$, the weighted character $\sum_X c(X,i)\Theta_X(y)$ equals the Cartan numerator sign times the determinant sum `hb.quotientSum S B i`.
* The function $V(r)=\sum_X c(X,[r])v(X)$ satisfies `Chamber.FactoredComparison` at the fixed twisted target.

The unique solution consists of the pairing of `alternatingPacket` and the array `twistedValue hn z t b u`. Indeed the source gives `E.Stable J`, so `alternatingPacket_iff` fixes the coefficients in the first condition. Substituting these same coefficients in the second gives `alternatingPacket_factored_iff`, proved by the block reduction and `twistedComparison_iff` using the support bijection.

For discrete matching data the existence of such a stable source is equivalent to outer stability by `Chamber.stable_iff_source`. This characterization concerns the specified packet model and finite twisted sums. It does not assert Whittaker genericity, the local Langlands identification or a twisted trace formula for extensions of representations.
