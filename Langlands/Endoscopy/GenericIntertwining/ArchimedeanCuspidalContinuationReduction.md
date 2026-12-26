# Descent of the entire Jacquet family through minimal principal series

`cuspidalJacquetContinuation_of_inputs` proves `CuspidalJacquetDescent`, the implication from five hypotheses to `CuspidalJacquetContinuation`. The argument combines the quotient construction of Wallach, *Real Reductive Groups II*, §§15.6.6–15.6.7, with the characterization of continuous Whittaker functionals on minimal induction in Theorem 15.6.1. The proof compares functionals on $G$ itself. It uses a finite sum to allow several open orbits for disconnected $G$.

Write $I_x$ for the smooth normalized induction from $P$ with inducing data $\sigma$ at the exponent $x$. The hypothesis `CuspidalQuotientStages` supplies a minimal principal series $I^0_\eta$ induced from $\delta$ and continuous equivariant surjections
$$
T_x:I^0_{\eta(x)}\longrightarrow I_x,\qquad \eta(x)=\xi+\iota x.
$$
The compact zero Levi of the minimal pair and the unitary irreducibility of $\delta$ imply that its carrier is finite-dimensional. The hypothesis also supplies a decomposition $T_x=\sum_i L_{i,x}$ into continuous $U$-intertwiners. Each summand has an associated minimal cell $c_i$. For fixed $i$ the values of $L_{i,x}F$ on the desired Jacquet slice depend only on the values of $F$ on the slice of $c_i$, independently of $x$.

## One form for each summand

Let $C$ be the translated positive cone supplied by the convergence hypothesis. For $x\in C$, `integralFunctional` forms the linear functional $J_x$ given by the absolutely convergent integral. `JacquetIntegralWhittaker` gives its transformation law. The topology needs a separate argument. In `continuous_of_integral`, take the exponent and functional constant on $\mathbb C$. Any flat section of this family is constant because its values on the maximal compact subgroup determine it. The resulting scalar functions are analytic, so `Continues.continuous_of_one` applies with `SmoothWhittaker.continuous_eval`. This uses continuity of the inducing form on smooth vectors only.

In `stages_component` fix $i$ and write $\Lambda_x=J_x\circ L_{i,x}$. This is a continuous Whittaker functional. When $F$ vanishes on the slice of $c_i$, comparison with the zero section shows that $L_{i,x}F$ vanishes at all points of integration. Thus $\Lambda_x(F)=0$, as required for `MinimalWhittakerBruhat`. That hypothesis gives a form $\mu_x$ representing $\Lambda_x$ by integration on sections with compactly supported restriction to the slice of $c_i$. For each smooth vector $v$, `OpenCellJacquetSections` gives such a section $F_x$ with restriction $\varphi(n)v$. The same scalar function $\varphi$ works at all exponents, with integral against $\chi^{-1}$ equal to one. Thus `integral_slice` gives
$$
\mu_x(v)=\Lambda_x(F_x)=J_x(L_{i,x}F_x).
$$
Choose $x_1\in C$ by `nonempty_positiveConeTranslate`. The comparison property of the summand implies that $L_{i,x}F_x$ and $L_{i,x_1}F_{x_1}$ agree at every point used in the original Jacquet integral. Hence $\mu_x(v)=\mu_{x_1}(v)$ on smooth vectors. This equality suffices because `smooth_eval` puts every value of a smooth induced section in that space.

## Comparison throughout the chamber

Apply `MinimalJacquetContinuation` to $\mu_{x_1}$ and write $\Omega_i$ for the resulting entire family. The parameter $\eta(x)$ need not be in the minimal convergence chamber. For sections with compactly supported restriction, `EntireJacquet.integral_of_compactSlice` proves the integral formula at **every** exponent. Indeed, join the desired exponent at $z=0$ to a point of the minimal chamber at $z=1$ along a complex affine line. Flat transport multiplies values by a scalar and preserves compact support on the cell. The integrand is continuous with compact support, using continuity of the form in finite dimension. Thus `Flat.analytic_jacquet` gives an entire integral along this line. It agrees with the entire family near $1$ by openness of the chamber and hence at $0$ by the identity theorem.

It follows that $\Lambda_x-\Omega_i(\eta(x))$ vanishes on the compactly supported tests for $x\in C$. These include every section vanishing on the slice, since the zero function has compact support. The difference is continuous by the pullback argument and `EntireJacquet.continuous_of_finiteDimensional`. The uniqueness clause of `MinimalWhittakerBruhat` gives $J_x\circ L_{i,x}=\Omega_i(\eta(x))$. Sum these identities and put $\Omega^{\mathrm{sum}}=\sum_i\Omega_i$, a weakly entire family by finite summation. Then
$$
J_x\circ T_x=\Omega^{\mathrm{sum}}(\eta(x))\quad (x\in C).
$$

## Descent at every exponent

The displayed equality implies vanishing on $\ker T_x$ in $C$. In `stages_kernel`, take any exponent $x$ and $F\in\ker T_x$. Flatly transport $F$ over the image under $\eta$ of the line from $x$ to a point of $C$. Compact locality of $T$ keeps the transported sections in the respective kernels, since their images vanish on the maximal compact subgroup. Evaluating $\Omega^{\mathrm{sum}}$ gives an entire function vanishing near $1$, hence also at $0$.

Now `descendForm` factors through the quotient by the kernel and uses its linear equivalence with the target of a surjection. The resulting $\Omega(x)$ satisfies $\Omega(x)\circ T_x=\Omega^{\mathrm{sum}}(\eta(x))$. Surjectivity and equivariance of $T_x$ give the Whittaker law, and the comparison in $C$ gives the required integral there.

Finally `stages_analytic` lifts a flat family along an arbitrary affine line. Lift its value at zero through the corresponding surjection, then transport this lift flatly. Compact locality and determination by compact restriction ensure that this gives a lift at every point. The evaluation of $\Omega$ therefore equals the evaluation of $\Omega^{\mathrm{sum}}$ on a flat family along the composed affine line, proving the analytic clause of `EntireJacquet`.
