# Lifting the quadratic symbol through infinitesimal conjugation

Let \(a\) be a split base point and write the Lie algebra as the direct sum \(O\oplus F\) of the transverse range and fixed space. Set \(b=a\exp Y\), \(T=\operatorname{ad}Y\), and \(P(T)=\int_0^1\exp(tT)\,dt\). In right-translated coordinates the infinitesimal conjugation operator at \(b\) is \(D_b=1-\operatorname{Ad}(b)\).

For \(Y\) near zero, `exponentialSliceSymbolLift` is a smooth family of linear operators \(L_Y\). With \(\pi_F\) the projection onto \(F\) followed by inclusion, the theorem `exists_exponentialSliceSymbolLift` gives

\[
D_b L_Y = 1-P(T)P(-T)\pi_F .
\]

On \(O\) the lift is the inverse transverse derivative, available by the determinant formula on the split slice. On \(F\), \(D_b=1-\exp T=-T P(T)\). The second exponential difference factor gives \(1-P(T)P(-T)=T R(T)\) for a smooth \(R\). All the factors commute with \(\operatorname{Ad}(a)\), so the lift on the fixed summand can be taken to be \(-P(T)^{-1}R(T)\). The inverses vary smoothly on the open neighborhood where both operators are units.
