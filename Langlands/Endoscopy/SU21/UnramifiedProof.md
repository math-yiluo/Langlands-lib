# The unramified coefficient and a normalized tensor at one quarter

Let $E/F$ be a quadratic extension of $p$-adic fields with the module
topology and equal absolute ramification indices. Put $q=\#k_F$ and
$x=q^{-1/2}$. For the trivial inducing characters $\chi=\mu=1$, the
coefficient at $s=1/4$ is $(1+x+x^2)^{-1}$. The tensor calculation gives
the reciprocal directly. It constructs a section $f$ for which the
Whittaker integrals before and after intertwining satisfy

$$
\Omega(f)=1,\qquad \Omega(Jf)=1+x+x^2.
$$

Here $\psi_F=\psi$ is a nontrivial unitary additive character of $F$ of
conductor zero and $\psi_E=\psi\circ\operatorname{Tr}_{E/F}$. We use the self-dual
measures $dx$ on $F$ for $\psi$, $dz$ on $E$ for $\psi_E$, and $dy$ on
the trace-zero line $E_0$ for the pairing $\psi\circ\beta$.

This is a specialization of Proposition 2.7.4 of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, §2.7, printed
pp. 60–62 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The parameter $1/4$ and the normalization $\Omega(f)=1$ are choices for
this example.

In `Langlands.Endoscopy.SU21`, `UnramifiedQuarter.unramified_of` derives
[`UnramifiedStatement F E TF TE`](Unramified.md) from the meromorphic
coefficient formula [`CoefficientStatement`](Coefficient.md) and the
three-gamma evaluation [`TestEvaluationStatement`](TestEvaluation.md).
The theorem `Langlands.Endoscopy.SU21.unramified` supplies both inputs:
`coefficientStatement` from [CoefficientProof](CoefficientProof.md) and
`testEvaluation` from [TestEvaluationProof](TestEvaluationProof.md).
It thus proves `UnramifiedStatement F E TF TE` for all such data.
The two fields may lie in independent universes.

## Residue field and trace conductor

Equal absolute ramification indices give
$[k_E:k_F]=[E:F]=2$ by
`LocalClassField.residueFinrank_eq_of_ramificationIndex_eq`.
Counting the elements of this vector space by
`Module.natCard_eq_pow_finrank` gives $q_E=q^2$ (`residueCardinality_eq_sq`).
The same hypothesis gives $n(\psi_E)=n(\psi)=0$ by
[`additiveConductor_traceCharacter_of_ramificationIndex_eq`](../../LocalFactor/BrauerKernel/UnramifiedExponent.md).

For a field $K$ with residue cardinality $q_K$, `spectralVariable` means
$q_K^{-s}=\exp(-s\log q_K)$. The identity $q_E=q^2$ gives
$q_E^{-s}=q^{-2s}$ (`spectralVariable_eq_of_sq`).

## The norm character

`isNormSign_unramifiedSign` identifies the sign
$\eta(a)=(-1)^{\operatorname{ord}_F(a)}$ by its kernel. Take the nontrivial
quadratic character $\eta_0$ of $F^\times$ with kernel $N_{E/F}(E^\times)$
from [`existsUnique_isNormSign`](NormSignProof.md). The level-zero unit
group in `mem_principalUnits_zero` is $\mathcal O_F^\times$. Its elements
have $\operatorname{ord}_F=0$, equivalently multiplicative valuation one.
By `map_normUnits_principalUnits` at level zero,
$N_{E/F}(\mathcal O_E^\times)=\mathcal O_F^\times$. Thus $\eta_0$ is
trivial on the kernel of the normalized absolute value
(`normalizedAbs_eq_one_iff_discreteValuation`).

For a uniformizer $\pi_F$, `eq_unramifiedCharacter` now gives
$\eta_0(a)=\eta_0(\pi_F)^{\operatorname{ord}_F(a)}$. The value at
$\pi_F$ squares to one and cannot be one, since that would make $\eta_0$
trivial. Hence it is $-1$ (`eq_neg_one_of_sq_eq_one`), so $\eta=\eta_0$.
In particular $\ker\eta=N_{E/F}(E^\times)$.

## Tate factors at conductor zero

On $K=F$ or $E$, `multiplicativeConductor_eq_zero_iff` characterizes
conductor zero by triviality on $\mathcal O_K^\times$. This holds for
the trivial character and for $a\mapsto z^{\operatorname{ord}_K(a)}$,
including $\eta$ on $F$, and is preserved by inversion
(`multiplicativeConductor_one`, `multiplicativeConductor_unramifiedCharacter`,
`multiplicativeConductor_inv_eq_zero`).

Let $\alpha$ have multiplicative conductor zero. For $\psi_K$ of conductor
zero with self-dual Haar measure, `integerRing_toReal_of_isSelfDual` gives
$\operatorname{vol}(\mathcal O_K)=q_K^{-0/2}=1$. Thus the unramified
branch of `epsilonAt` reduces to
$\alpha(\pi_K)^0 q_K^{0}\operatorname{vol}(\mathcal O_K)=1$
(`epsilon_eq_one`). In particular
$\lambda(E/F,\psi)=\varepsilon_F(1/2,\eta,\psi)=1$.

With $L_K(s,\alpha)=(1-\alpha(\pi_K)q_K^{-s})^{-1}$, `tateGamma_eq` gives

$$
\gamma_K(s,\alpha,\psi_K)
=\varepsilon_K(s,\alpha,\psi_K)\frac{L_K(1-s,\alpha^{-1})}{L_K(s,\alpha)}
=\frac{1-\alpha(\pi_K)q_K^{-s}}{1-\alpha(\pi_K)^{-1}q_K^{-(1-s)}}.
$$

`tateGamma_one` specializes this to $\alpha=1$. The proof rewrites
division as multiplication by the inverse and uses $(z^{-1})^{-1}=z$.
This works even at zero with Lean's convention $0^{-1}=0$.

## The coefficient as a function of the parameter

The restriction `restrictChar F 1` and the character `inducingChar 1 1`
are trivial by evaluation on each element. Using $\lambda=1$,
$q_E^{-s}=q^{-2s}$ and $\eta(\pi_F)=-1$ (`unramifiedSign_uniformizer`),
`coefficientFactor_eq` gives

$$
\lambda^{-1}\gamma_E(s,1,\psi_E)\gamma_F(2s,\eta,\psi)
=\frac{1-q^{-2s}}{1-q^{-(2-2s)}}\cdot
 \frac{1+q^{-2s}}{1+q^{-(1-2s)}}.
$$

The right side is `unramifiedFactor TF s`. Both plus signs come from the
uniformizer value of $\eta$, which equals its own inverse. This equality
of the two Lean functions holds on all of $\mathbf C$ with the division
convention above. In particular it gives the required pointwise equality
on $0<\Re s<1/2$.

Applying `CoefficientStatement` with the two trivial unitary characters
and the norm sign gives `IsLocalCoefficient` for the left side. Rewriting
by the function equality transfers that property to `unramifiedFactor TF`.
The coefficient equation for entire sections and their continued images
holds on a punctured neighbourhood of every parameter. This formulation
leaves the value at a pole unspecified by the equation.

## Evaluation at one quarter

Since $q>1$, $x=\exp(-\tfrac12\log q)$ is real and $0<x<1$
(`spectralVariable_half`). At $s=1/4$, the arguments $2s$ and $1-2s$
equal $1/2$, while $2-2s=3/2$. Using `spectralVariable_add` twice gives
$q^{-3/2}=x^3$. Hence `unramifiedFactor_quarter` follows from

$$
\frac{1-x}{1-x^3}\cdot\frac{1+x}{1+x}=\frac{1}{1+x+x^2}.
$$

Indeed $1-x^3=(1-x)(1+x+x^2)$ and each factor being cancelled is nonzero.

## A tensor with Whittaker integral one

By [`testSection`](TestSectionProof.md) there are Schwartz–Bruhat functions
$\varphi$ on $E$ and $h$ on $E_0$ such that $\widehat\varphi$ is supported
away from zero and $c=\widehat\varphi(-1)\widehat h(0)\ne0$. Keep
$\varphi$ fixed to preserve its Fourier support. Replace $h$ by $c^{-1}h$,
whose line Fourier transform at zero is $c^{-1}\widehat h(0)$ by
`integral_const_mul`. For $s=1/4$ and $\chi=\mu=1$, `testSection` gives
$f\in I(1/4,1,1)$ with

$$
f(\widetilde w^{-1} n(b,t))=\varphi(b)c^{-1}h(t),\qquad
\Omega(f)=\widehat\varphi(-1)c^{-1}\widehat h(0)=1.
$$

The argument $-1$ comes from the factor $\psi_E(-b)$ in `whittaker`
with the positive Fourier kernel.

Since $0<1/4<1/2$, `TestEvaluationStatement` applies to this tensor.
Write $Jf$ for `intertwine dz dy f`. The conclusion
[`WhittakerIntegrable`](Whittaker.md) means that for every $b\in E$ the inner
integral over $t\in E_0$ converges absolutely, and the resulting function
of $b$ multiplied by $\psi_E(-b)$ is integrable on $E$. The norm lift
`normLift F 1` is also trivial, so the evaluation reads

$$
\Omega(Jf)=\frac{\gamma_F(1/2,1,\psi)}{\gamma_E(1/4,1,\psi_E)\,
\gamma_E(1/2,1,\psi_E)}\,\Omega(f).
$$

Applying `tateGamma_one` and writing $q^{-n/2}=x^n$ by
`spectralVariable_half_pow` gives

$$
\gamma_F(1/2,1,\psi)=\frac{1-x}{1-x},\qquad
\gamma_E(1/4,1,\psi_E)=\frac{1-x}{1-x^3},\qquad
\gamma_E(1/2,1,\psi_E)=\frac{1-x^2}{1-x^2}.
$$

The numbers $1-x$, $1-x^2$ and $1-x^3$ are all nonzero. Clearing these
factors yields $\Omega(Jf)=(1-x^3)/(1-x)=1+x+x^2$.
