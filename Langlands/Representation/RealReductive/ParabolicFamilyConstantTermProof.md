# Vanishing of nilradical integrals for a centrally finite family

`ParabolicPair.parabolicFamilyConstantTerm` proves `ParabolicFamilyConstantTermStatement`
with `ConstantTermXiEstimateStatement` as an explicit premise. The method is a
one-dimensional version of Harish-Chandra, *Harmonic analysis on real reductive
groups I*, J. Funct. Anal. 19 (1975), §16, Lemma 1, printed p. 145, and §18,
Theorem 1, pp. 147–148.

Fix $m,Y$ and a nonzero split zero direction $H$. Write $Z(t)=Y+tH$ and form

$$
L_b(t)=e^{-\rho(Z(t))}\int_N F_b(nm\exp Z(t))\,dn.
$$

`ParabolicLineEstimates` gives integrability, hence linearity in $b$, and
also decay at both ends of the line. The ambient central annihilator acts
trivially on this family by the corresponding hypothesis on $F$.

`ParabolicLineDifferentiation` gives the derivative under the integral for a
right translate. In each nilradical direction the translated integral is
constant, so uniqueness of the derivative gives $L_{\iota(X)b}=0$. In the
split direction $H$ right translation shifts the parameter. Differentiating
the product with the exponential factor gives
$L_b'=L_{\iota(H)b}-\rho(H)L_b$. These are exactly the inputs to
`parabolicDifferentialVanishing`. Evaluating at zero and cancelling the
nonzero normalization gives the asserted vanishing for the original integral.
