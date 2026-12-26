# The pointwise product in the comparison of perturbations

`CorrectionProductLaws` gives the family calculation preceding (2)
in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.5, pp. 194–195. The parameter is $i\Lambda$.
Write $[c]_M$ for the regular limit at zero of the chamber sum
with inverse $\theta_P$ factors. Assume a root set and a Levi space.

1. For two smooth chamber families $c,d$ satisfying the wall
   conditions, $[cd]_M=\sum_Q[c^Q]_M d'_Q(0)$, where
   $c^Q_P=c_{Q\cup P}$ on chambers of the Levi of $Q$.
2. Let $r$ be `correctionFamily` for a vector map $\sigma$ along
   each nonzero restricted root line and a real base function $b$.
   Each positive restricted root $\alpha$ occurs once, with factor
   $\exp(i\Lambda(\sigma(\alpha))\log(b(\alpha))/2)$.
   If the weights satisfy `PrimeWeights` for a family $v$, then
   $\sum_L r_M^L w_L=[rv]_M$, where $r_M^L$ uses the roots
   vanishing on $\mathfrak a_L$.
3. For the perturbation data of `ModifiedDescent`, suppose the
   projected modified and Arthur vectors lie on the respective
   restricted root lines. Require the projected Arthur vectors of
   each Levi to agree with the ambient ones on its nonzero restricted
   roots. At each quotient point assume one family $v$ represents
   the uncorrected `ArthurData.quotientWeight` by `PrimeWeights`,
   and its face restrictions represent the lifted lower weights
   in the same way. Then `FaceExpansion` holds for every torus
   parameter $t$,

   $$
   \sum_L r_M^L(t)v_L(g)=
   \sum_Q c'_Q(t)(r^{\mathrm{Art}}v)_M^Q(t,g).
   $$

The comparison family uses modified minus Arthur vectors and
$b(\alpha)=|\alpha(t)-\alpha(t)^{-1}|_F$. The identity is algebraic
in the family factors, with Lean's real logarithm even at zero.
The orbital application takes $t$ in general position. Realization
of the uncorrected weights and compatibility of the projected
vectors are hypotheses of the third assertion.
