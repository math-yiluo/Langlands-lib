# Reflection norms on the dual side

The Weyl comparison for the evaluation cup in the study of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* I,
I.6.3(13), needs a lift of each simple reflection to an involution
commuting with its centralizer. Here are two sufficient criteria for
`TorusLogCup`. Assume the exponential is onto in each degree and the
reflection \(s\) acts trivially on the coefficients.

Write \((x,v)\) for the geometric cycle and \((z,r)\) for the dual cycle.
`FixedLog` requires logarithms \(L_1=L_s=0\) and \(sS=S\) for the
cochain and point respectively, in additive notation for logarithms.
With these choices the lift with scalar \(1\) squares to the identity.
For \(gs=sg\), `FixedLog.localLift` reduces commutation to triviality
of the two evaluations
\[
  b_g(gx_s),\qquad (c_{g,s}-c_{s,g})(gs v).
\]
Here \(b_g=gS-S-dL_g\) and \(c_{g,h}=L_g+gL_h-L_{gh}\).
In both criteria the resulting lift is transported to any other choice
of logarithms by the change of cup cochain.

* `of_point_norms` assumes \(x_s=z_s=1\) and that both points are norms
  \(u\,s(u)\). Take \(S=W+sW\) for a logarithm of the dual norm preimage.
  The first evaluation is trivial because \(x_s=1\). The second vanishes
  on norms because the difference is \((1-s)L_g\).
* `ReflectionNorm.dual_localLift` assumes `ReflectionNorm` on the dual
  cycle alone. Write \(r=r_0\,s(r_0)\), choose a logarithm \(W\) of
  \(r_0\) and again take \(S=W+sW\). For \(g\) in the centralizer
  outside \(\{1,s\}\), choose \(u\) with \(z_g=u\,s(u)\) and
  \(du=g(r_0)/r_0\). For a logarithm \(A\) of \(u\), put \(L_g=A+sA\).
  Now \(c_{g,s}=c_{s,g}\) and \(b_g=(1+s)(gW-W-dA)\), a norm in the
  exponential kernel. For \(1,s\), both conclusions follow directly
  from the normalizations. This norm evaluates trivially on \(gx_s\)
  since the cycle equation gives \(s(x_s)=x_s^{-1}\).
