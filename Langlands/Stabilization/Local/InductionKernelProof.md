# Proof of the section kernel identity

`InductionKernel.inductionKernel` proves `InductionKernel.Statement`
assuming `InductionEntries.Statement` and `TwistedIwasawa.Statement`.
Fix \(R,P\) satisfying `WeightedPadic.Induces` and Levi tests \(B\)
satisfying `InductionEntries.Values` for \(L,f\). Write \(r\) for the
chart's positive root and \(\chi_\nu(m)\) for the phase at \(e(H_M(m))\).

## Constructing the columns

For fixed \(k,v\), `columns` forms the function
\(x\mapsto E_\nu(B(x,k))v\), where \(E_\nu\) is `entry`. Right
invariance of \(B\) in \(x\) under a common open subgroup proves local
constancy. For \(b\) in the Levi and \(u\) in the radical, entry
covariance gives
\[
 (\chi_\nu B(i(b)ux,k))(bm)
   = \frac{r(b)}{r(1)}\chi_\nu(b)\,(\chi_\nu B(x,k))(m).
\]
Here `phase_mul` uses the zero origin of the height to prove
multiplicativity. Thus the new test is a left translate by \(b\)
multiplied by `inducingFactor`. Applying
`Hecke.integratedAction_leftTranslate` to \(Av\) gives exactly the
section covariance at \(\nu\). Restricting the codomain to that section
space and applying \(R_\nu^{-1}\) gives a linear map \(C_k\) into the
space at zero.

## Evaluating the integral

To evaluate the full operator, compose the given functional with
evaluation at \(x\) after \(R_\nu\). `Hecke.integratedAction_dual`
expresses the pairing as a scalar integral. Its integrand is a smooth matrix
coefficient times the compactly supported test, hence integrable. Pull
it back along the measure-preserving twisted Iwasawa map, reassociate
the three product measures, and apply Fubini with the compact variable
outermost and the radical variable innermost. Integrability of the
slices for almost every compact variable suffices.

At \(d=x^{-1}j(m)\alpha(uk)\), `at_chart` applies the twisted action in
`Induces` with remaining argument \(uk\). The source restriction makes
\(\omega(u)=1\), and
section covariance at the identity of the Levi gives the same section
value at \(uk\) and \(k\). The inner integral thus acts only on the
test. The twisted action contributes the full \(r(m)\), so
\(r(m)\int_U f(d)\,du=B(x,k)(m)\). Writing \(v_k=(R_\nu w)(k)\), the
remaining integrand on \(K\) is
\[
 \omega(k)\int_M \chi_\nu(m)B(x,k)(m)\,
                \ell(\pi(m)A v_k)\,dm
 = \omega(k)\,\ell\big((R_\nu C_k v_k)(x)\big).
\]
The equality uses the dual action formula on the Levi and the column
identity. Integrating over \(K\) proves the assertion for every
algebraic linear functional \(\ell\).

The twisted action used here comes from J.-L. Waldspurger,
*La formule des traces locale tordue*, arXiv 1205.1100v2, §2.5 (3),
p. 37, with the character twist of §2.6, p. 38
(`waldspurger-2012-formule-traces-locale-tordue`, SHA-256
`1b9968515769449494c58d418cd3ddf79bbeed48f2b8b4ff02d2de8d81abc89d`).
