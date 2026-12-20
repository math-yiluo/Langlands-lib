# Specializing the intertwining diagram on the image

`Langlands.Endoscopy.CoTempered.MainDiagram.specialization` proves
[`SpecializationStatement`](DiagramSpecialization.md). The scalar is the value
of an analytic extension of the ratio $r=N/D$. The proof uses only the
punctured values of $N,D$ and the bottom operator $B$.

## Comparison away from zero

Write $V$ for the vertical map from the sorted induction to the image of the
long map and $i$ for the inclusion of that image. Primes denote the second
column. The horizontal maps are $S$ at the top, $M$ on the image and $B$
at the bottom. By `RawComparison`, $M=aJ$, $B=bJ_0$ and $J_0i=i'J$.
Since $a=hN$ and $b=hD$ with $h,N,D$ nonzero, $a=rb$. Hence

\[
 i'M=a i'J=r b J_0i=rBi.
\]

`compare_paths` uses this equality twice. Precomposing with $V$, applying
`Upper` in the form $BiV=i'V'S$ and cancelling the injection $i'$ gives
$MV=rV'S$. Multiplying instead by $r^{-1}$ gives $Bi=r^{-1}i'M$ on the
entire image, even if $V$ does not reach every vector there.

## Recovering the unit

Transport $MV$ and $V'S$ to the fixed spaces at zero with the sorted and
target charts. Call the resulting paths $L_s$ and $R_s$. Both have analytic
coefficients by `Charts.Regular`. At zero the charts are identities.
Injectivity of $M$ and the nonzero test for $V$ give $L_0x\ne 0$ for some
$x$. The two naturality identities give
$e_I V'S=V e_2 S$ at zero (`natural_vertical`). Thus the nonzero test for
$V e_2 S$ gives $R_0y\ne 0$ for some possibly different $y$.

In `specialize_paths`, choose an algebraic linear functional $m$ with
$m(R_0y)\ne 0$ by `Module.Projective.exists_dual_ne_zero`. The function

\[
 u(s)=\frac{m(L_s y)}{m(R_s y)}
\]

is analytic at zero. Its denominator stays nonzero near zero by continuity,
so $L_s=r(s)R_s$ on the punctured neighborhood gives $u(s)=r(s)$ there.
For every vector $v$ and linear functional $\ell$, the analytic functions
$\ell(L_s v)$ and $u(s)\ell(R_s v)$ therefore extend the same punctured
germ. By [`ExtendsAtZero.unique`](../ArthurGamma.md) their values at zero
agree. Injectivity of evaluation into the algebraic double dual
(`Module.eval_apply_injective`) gives $L_0v=cR_0v$ for $c=u(0)$.
Since $L_0x\ne 0$, this forces $c\ne 0$.

## The two specializations

For a section constant in the source chart, `extend_on_image` multiplies
its analytic coefficient of $i'M$ in the bottom chart by $u^{-1}$. The
punctured comparison identifies this product with the corresponding
coefficient of $Bi$. The chart identities give the coefficient of
$c^{-1}i'M$ at zero, as required by `OnImage`. This argument allows a pole
of $B$ on other sections.

Finally $MV=cV'S$ at zero gives $V'S=c^{-1}MV$. Applying $e_I$ and using
`natural_vertical` again gives $(e_I M)V=cV(e_2S)$, precisely
[`Commutes`](MainDiagram.md) with the same extension value.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
Theorem 6.5.1 and Steps 1–5, pp. 114–118. The formal implication takes the
punctured rectangle of Steps 1–2, the raw comparison and factorizations
of Step 3, the regularity and nondegeneracy inputs for Step 4 and the
naturality identities of Step 5 as hypotheses. Applying it to the classical
group diagram also requires identifying $N/D$ with the gamma quotient.
