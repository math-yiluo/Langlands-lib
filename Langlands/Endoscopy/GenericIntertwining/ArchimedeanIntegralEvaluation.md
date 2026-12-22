# Evaluation of the shifted integral

For a Weyl lift $w$, `origin` takes an intertwiner $A$ to the linear map
$F\mapsto (AF)(1)$. Intertwining implies that applying this map to
$\operatorname{Ind}(g^{-1})F$ gives $(AF)(g)$. Evaluation at any fixed
group element is continuous for the smooth topology by translation to the
identity and continuity of compact restriction.

Write $U_0$ for the interior of the region of integrability of the scalar
weight. Under the Borel and measure transformation hypotheses of
`ArchimedeanIntegral`, and for unitary inducing data, `integralFamily` takes
the value of the integral operator on $U_0$ and zero elsewhere. Each operator
is continuous. Regularity of its evaluation family is asserted only on $U_0$.

For the point tests in `regular_integralFamily` evaluate the smooth output
transported to parameter zero at $g$ and apply a continuous linear functional.
The smooth test theorem of `ArchimedeanWeylSmooth` gives holomorphy. Multiplying
by the inverse transport factor
$\exp(-(w\nu)(H_Q(g)))$ recovers the desired test. For the compact tests,
transport preserves compact restrictions, so `analyticOnNhd_compactRestriction`
applies directly. Translating the input parameter by the determinant shift
$\delta$ gives `regular_shiftedIntegral` on $U_j=U_0-\delta$.

`integralMoment` precomposes evaluation of the unshifted integral with
`momentMul` on sections at $\nu+\delta$. Suppose the measure is finite on
compact sets and the quotient admits opposite representatives. If the
coefficient $e$ is constant on $N_Q w$, then on $U_0$ this moment equals
$e(w)$ times the shifted evaluation. Indeed $U_0\subseteq U_j$ ensures that
both integral formulas apply, and the multiplier is constant on representatives
in the integral at the identity. This proves `extendible_integralMoment_of_constant`
without introducing a denominator.
