# Modified gamma normalization of the split SL₂ intertwiner

The theorem `Langlands.Endoscopy.SL2.normalization` proves
[`NormalizationStatement`](SL2Normalization.md) for every $p$-adic field
with its supplied topological data. For a unitary character $\chi$ and a
self-dual measure for $\psi$, it combines
[continuation of the intertwiner](SL2ContinuationProof.md) with the
[local coefficient identity](SL2CoefficientProof.md). It concerns the split
rank-one case of AGIKMS, *Local intertwining relations and co-tempered
A-packets of classical groups*, arXiv:2410.13504v3, Theorem 1.8.1 (1),
p. 27. The normalization is that of pp. 24–25, and the lift, parameter
and order of the two Whittaker functionals are those of §2.7,
Proposition 2.7.3, pp. 58–59.

## Removing the common Euler factor

Write $L(s)=L(s,\chi)$, $D(s)=L(s,\chi^{-1})$, and let $J_0$ denote
`regularizedJ`. Since `continuedJ` is $L(s)J_0(s)$, whenever $L(s)\ne0$
we have

$$
\gamma_A(s)\,\mathrm{continuedJ}(s)
=\frac{\epsilon(s)L(1+s)}{L(s)}\,L(s)J_0(s)
=\epsilon(s)L(1+s)J_0(s)=R(s).
$$

For $\Re s>0$, continuation gives both the required nonvanishing and
agreement with the integral on every section. For the germ assertion,
$1/L(s)$ is entire. It is $1$ in the ramified case and the Euler
denominator $1-\chi(\varpi)q^{-s}$ in the unramified case. The denominator
cannot vanish in the right half-plane since $|\chi(\varpi)|=1$ and $q>1$.
In particular $1/L(1)\ne0$. The identity principle rules out zeros
accumulating at any point. The displayed cancellation thus holds on a
punctured neighborhood of every parameter, even at a pole of $L$.

## Analytic dependence and intertwining

For a family $f$ and a fixed $g$, continuation gives the entire function
$z\mapsto J_0(-z)f_{-z}(g)$. Composing with negation gives the same
assertion in the parameter $s$. The [Gauss epsilon factor](../LocalFactor/Abelian/GaussEpsilon.md)
is entire by `epsilonAt_differentiable`. The shifted Euler factor is
meromorphic by `lFactorAt_meromorphicNFOn`, and analytic at zero by
`analyticAt_lFactorAt_of_regular` at the argument $1$. Multiplying these
three functions gives meromorphy and regularity at zero for $R(s)f_s(g)$.
For $\Re s>-1$, scaling the intertwining map realizing $J_0(s)$ by
$\epsilon(s)L(1+s)$ realizes $R(s)$ on the induced representations.

## Whittaker specialization

The defining difference commutes with scalar multiplication and
`integral_const_mul` pulls the scalar through the integral. Thus
`stableOmega` is homogeneous. The local coefficient equation with Euler
factors cleared gives

$$
\epsilon(s)\,\Omega_{-s,\chi^{-1}}(J_0(s)f)
=D(1-s)^{-1}\,\Omega_{s,\chi}(f).
$$

Multiplication by $L(1+s)$ therefore yields the factor $L(1+s)/D(1-s)$
for the normalized operator. Both shifted values are regular and nonzero
on $-1<\Re s<1$ because $\chi$ and $\chi^{-1}$ are unitary. If
$\chi^{-1}=\chi$, the ratio at zero is $L(1)/L(1)=1$. This proves
Whittaker preservation without dividing by a gamma value at zero.
