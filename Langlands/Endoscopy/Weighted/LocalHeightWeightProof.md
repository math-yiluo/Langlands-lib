# Local heights and the volume of Arthur’s polytope

`Langlands.Endoscopy.Weighted.localHeightWeight` proves
`LocalHeightWeightStatement` from [ArthurWeight](ArthurWeight.md). Let $M$ be
a group scheme over a nonarchimedean local field $F$ with residue cardinality
$q$, and put $\ell=\log q$. Write $H_v(m)$ for `valuationHeight M m` and
$H_{\log}(m)$ for `(localHeight M m).toAdd`. Both are additive functionals on
$X_F^*(M)$.

## Comparing the functionals

Fix $m\in M(F)$ and a rational character $\chi$. Put
$n=\operatorname{val}_F(\chi(m))$. By `localHeight_apply` and
`Plancherel.rationalNormLogarithm_eq_intValuation`,

$$
H_{\log}(m)(\chi)=(-\ell)n=\ell(-n)=\ell H_v(m)(\chi).
$$

The last equality uses the minus sign in `valuationHeight`. Extensionality
therefore gives $H_{\log}(m)=\ell H_v(m)$ in the real vector space of
additive functionals. Also, [the local height identity](../LocalHeight.md)
`exp_localHeight` gives $|\chi(m)|_F=\exp(H_{\log}(m)(\chi))$ for the
residue-normalized absolute value. Taking the natural logarithm and using
`Real.log_exp` gives the other character equality.

## Projecting the negative heights

Let $\pi$ and $\pi'$ be the supplied real linear maps into $V$ and $W$,
with $\pi'(h)=e(\pi(h))$ for every functional $h$, where $e:V\to W$ is the
specified linear equivalence. For each member $m_i$ of the finite family,
set $y_i=\pi(-H_v(m_i))$. Moving the scalar through negation and $\pi'$,
then applying compatibility at $-H_v(m_i)$, gives

$$
y'_i=\pi'(-H_{\log}(m_i))=\ell\,\pi'(-H_v(m_i))=\ell\,e(y_i).
$$

Since `LocalField.residueCardinality_gt_one` gives $q>1$, we have $\ell>0$.
With the given additive Haar measures satisfying $\nu=c\,e_*\mu$ for $c>0$,
apply [weightTransport](WeightTransportProof.md) to this equality of families
with dilation $\ell$ and translation zero. The resulting convex hull volumes
satisfy

$$
\operatorname{arthurWeight}_{\nu}(y')
  =c\,(\log q)^{\dim_{\mathbb R}V}\operatorname{arthurWeight}_{\mu}(y).
$$

The exponent comes from the ambient space $V$. The argument does not require
the projected vertices to span $V$ or the character group to have finite rank.
