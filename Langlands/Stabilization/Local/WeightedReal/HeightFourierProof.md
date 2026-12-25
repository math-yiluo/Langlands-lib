# Proof of the real height Fourier identities

`heightInversion` proves `HeightInversionStatement` in
[HeightFourier](HeightFourier.md). It combines `heightFourier`, which
proves `HeightFourierStatement`, with `projectedFourier`, which proves
`ProjectedFourierStatement` for every pair of linear maps $p:A\to B$ and
$i:B\to A$. The notation is that of the statement page: $e(s)=\exp(2\pi i s)$,
$C_J$ is `heightCoefficient J` and $\widehat b$ is `heightHat b`.

## Identification with Mathlib's transforms

Mathlib's Fourier transform on a real inner product space is
$\mathcal F f(w)=\int e(-\langle v,w\rangle)f(v)\,dv$ and its inverse
transform is $\mathcal F^{-1}f(w)=\int e(\langle v,w\rangle)f(v)\,dv$, both
for Lebesgue (Haar) measure `volume`. Hence $C_J=\mathcal F J$ by definition
(`heightCoefficient_eq_fourier`) and $\widehat b=\mathcal F^{-1}b$
(`heightHat_eq_fourierInv`). Since $\mathcal F^{-1}f(w)=\mathcal F f(-w)$,
`heightHat_neg` gives $\widehat b(-t)=\mathcal F b(t)$: the spectral weight
in the bilinear pairing is the Fourier transform of $b$.

## Absolute convergence, continuity and translation

For each $X$ the integrand $t\mapsto e(-\langle t,X\rangle)J(t)$ has the
same norm as $J$, so it is integrable exactly when $J$ is
(`integrable_heightCharacter`, from `Real.fourierIntegral_convergent_iff`).
Continuity of $C_J$ for integrable $J$ is the continuity of the vector
Fourier integral with a continuous character and a continuous pairing
(`continuous_heightCoefficient`, from
`VectorFourier.fourierIntegral_continuous`). The translation law
$C_{J(\cdot+u)}(X)=e(\langle u,X\rangle)C_J(X)$ is the substitution
$t\mapsto t-u$ in the integral, Mathlib's
`VectorFourier.fourierIntegral_comp_add_right` (`heightCoefficient_add`).

## The two pairings

Each transform of an integrable function is bounded by the $L^1$ norm of
the function: $|C_J(X)|\le\|J\|_1$ and $|\mathcal F b(t)|\le\|b\|_1$
(`Real.norm_fourier_le_integral_norm`). Both transforms are continuous, so
$X\mapsto C_J(X)b(X)$ and $t\mapsto J(t)\widehat b(-t)$ are integrable as
products of an integrable function with a bounded measurable one.

The bilinear identity is Fubini's theorem for the absolutely convergent
double integral $\iint e(-\langle t,X\rangle)J(t)b(X)\,dt\,dX$. In Lean it is
`VectorFourier.integral_fourierIntegral_smul_eq_flip`, which gives
$\int \mathcal F J\cdot b=\int J\cdot\mathcal F' b$, where $\mathcal F'$ is
the transform for the flipped pairing $(x,y)\mapsto\langle y,x\rangle$.
The real inner product is symmetric, so the flipped pairing is the inner
product itself and $\mathcal F' b=\mathcal F b$. With `heightHat_neg` this
is $\int_A C_J(X)b(X)\,dX=\int_A J(t)\widehat b(-t)\,dt$.

For the conjugate, `heightHat_conj_neg` moves the conjugation inside the
integral (`integral_conj`) and uses
$\overline{e(\langle X,t\rangle)}=e(-\langle X,t\rangle)=e(\langle X,-t\rangle)$,
which gives $\widehat{\bar b}(-t)=\overline{\widehat b(t)}$. The function
$\bar b$ is integrable, being the composition of $b$ with the continuous
real-linear map of complex conjugation. Applying the integrability
statements and the bilinear identity to $\bar b$, and rewriting with
`heightHat_conj_neg`, gives integrability of
$C_J\bar b$ and of $J\,\overline{\widehat b}$ and the sesquilinear identity
$\int_A C_J(X)\overline{b(X)}\,dX=\int_A J(t)\overline{\widehat b(t)}\,dt$.

## Inversion

`heightHat_coefficient` states that $\widehat{C_J}(u)=J(u)$ for every $u$
when $J$ is continuous and integrable and $C_J$ is integrable. It is
Mathlib's pointwise inversion theorem
`MeasureTheory.Integrable.fourierInv_fourier_eq`,
which needs continuity only at $u$.

## Projected inversion

Write $g(t)=\widehat b(-t)=\mathcal F b(t)$, so that $g$ is continuous and,
by hypothesis, integrable. Let $i$ be adjoint to $p$, that is
$\langle i(t),X\rangle=\langle t,pX\rangle$.

*Joint integrability.* The function $(u,t)\mapsto J(u+i(t))g(t)$ on
$A\times B$ is continuous. For fixed $t$, the integral over $u$ of
$|J(u+i(t))g(t)|$ is $\|J\|_1|g(t)|$ by translation invariance of Lebesgue
measure, and this is integrable in $t$. By the criterion
`MeasureTheory.integrable_prod_iff'` (Tonelli) the function is integrable on $A\times B$
(`integrable_shift_product`). Integrating out $t$ shows that
$S(u)=\int_B J(u+i(t))g(t)\,dt$, which is `spectralCutoff i J b`, is
integrable on $A$.

*The coefficient of $S$.* Multiplying by the character
$u\mapsto e(-\langle u,X\rangle)$, which has modulus $1$, keeps the double
integral absolutely convergent. `coefficient_of_shift_integral` swaps the
order of integration, applies the translation law to the inner integral
over $u$, giving $e(\langle i(t),X\rangle)C_J(X)g(t)$, and rewrites the
phase as $e(\langle t,pX\rangle)$ by adjointness. The outer integral is
then $C_J(X)\,\widehat g(pX)$. Since $b$ is continuous and integrable and
$\mathcal F b=g$ is integrable, pointwise inversion gives
$\widehat g(pX)=\mathcal F^{-1}\mathcal F b(pX)=b(pX)$. Hence
$C_S(X)=C_J(X)b(pX)$ for every $X$.

*Value of $S$ when $C_J$ is integrable.* Then `heightHat_coefficient`
writes $J(u)=\widehat{C_J}(u)$, so $|J(u)|\le\|C_J\|_1$ for all $u$. The
integral defining $S$ is then continuous in $u$ by dominated convergence
with majorant $\|C_J\|_1|g(t)|$. In the same way $b=\mathcal F^{-1}g$
pointwise, so $|b|\le\|g\|_1$, and $\Psi(X)=C_J(X)b(pX)$ is integrable as
the product of the integrable $C_J$ with a bounded continuous function.
Now $S$ is continuous and integrable, and its coefficient $C_S=\Psi$ is
integrable, so `heightHat_coefficient` applied to $S$ gives
$S(u)=\widehat{C_S}(u)=\widehat\Psi(u)$ for every $u$.
