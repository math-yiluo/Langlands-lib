# Proof of the regular elliptic sum for SL₂ in determinant coordinates

`Langlands.Stabilization.Elliptic.SL2.labesseLanglands` proves
[LabesseLanglandsStatement](LabesseLanglands.md), the regular part of the
passage from (5.7) to (5.9) in Labesse–Langlands, *L-indistinguishability
for SL(2)*, §5, pp. 755–756
(`labesse-langlands-1979-l-indistinguishability-sl2`). It uses two results
of the Library: `determinant`, the proof of
[DeterminantStatement](Determinant.md) in `DeterminantProof`, and
`Langlands.Stabilization.Coefficient.sl2Coefficient`, the proof of
[SL2CoefficientStatement](../../Coefficient/SL2Coefficient.md). The
argument is a rearrangement of absolutely convergent sums of complex
numbers; nothing is used about orbital integrals.

Notation: for a geometric class $b$ write $R_b$ and $A_b$ for its rational
and adelic classes, $\ell_b:R_b\to A_b$ for localization, $W_b$ for the
weights on $A_b$, and
$$
R(b)=\sum_{c\in R_b}W_b(\ell_b c)\ (\texttt{rationalMass}),\qquad
S(b)=\sum_{a\in A_b}W_b(a)\ (\texttt{stableMass}).
$$
For a nonsplit trace $t$ write $b_t$ for `I.cl t`.

## One geometric class

`rationalMass_eq_indicator` shows that, when $\ell_b$ is injective,
$$
R(b)=\sum_{a\in A_b}\mathbf 1_{\operatorname{im}\ell_b}(a)\,W_b(a).
$$
This is `Function.Injective.tsum_eq` applied to the indicator, whose
support lies in the image of $\ell_b$.

`signed_eq` takes any function $s$ on $A_b$ with
$(1+s(a))/2=\mathbf 1_{\operatorname{im}\ell_b}(a)$ for every $a$, and a
summable family $W_b$. Then $s(a)=1$ on the image and $s(a)=-1$ off it,
so $s(a)W_b(a)=2\,\mathbf 1_{\operatorname{im}\ell_b}(a)W_b(a)-W_b(a)$.
The indicator of a summable family is summable (`Summable.indicator`), so
$sW_b$ is summable and
$$
\sum_{a\in A_b}s(a)W_b(a)=2R(b)-S(b).
$$

`point` applies this at the geometric class of a regular torus point $z$
of a coordinate $d$. By `determinant`, `Labels z` is nonempty, $\ell_b$ is
injective, and for each labelling $L$ the arithmetic Artin sign
$a\mapsto\chi(L(a))$ (`sign d (L.adelic a)`) satisfies the two-term
average. Hence for **every** labelling
$$
\sum_{a}\chi(L(a))\,W_b(a)=2R(b)-S(b),
$$
so the signed sum does not depend on the labelling.

`hasTorusTerms_iff` restates `HasTorusTerms` with the instance
`⟨(p E).nonsquare⟩` written out; it holds by `Iff.rfl`. The two sides
differ only in nested proof terms, and the proof checks them with a raised
heartbeat limit.

## The signed torus terms

In `labesseLanglands` the summability hypothesis is over the dependent sum
$\Sigma_t A_{b_t}$. `Summable.sigma_factor` gives summability of
$W_{b_t}$ for each $t$, and `cl_spec` of the trace index carries it to the
geometric class of each regular torus point $(E,z)$ with
`I.tr ⟨E, z⟩ = t`. Each trace has a point above it because its fibre has
cardinality two (`card`), so $\ell_{b_t}$ is injective for every $t$.

Put $g(t)=2R(b_t)-S(b_t)$. By `point` and `cl_spec`, the function
$U_0(v)=g(\mathrm{tr}\,v)$ satisfies `HasTorusTerms`, and every $U$
satisfying `HasTorusTerms` equals $U_0$: choose a labelling at each point
and compare. This gives existence and uniqueness, and also the identity
$2R(b_{\mathrm{tr}\,v})=S(b_{\mathrm{tr}\,v})+U(v)$ for every $v$.

The data `∀ E, TorusDatum E` exist by the existence clause of
`sl2Coefficient`, chosen separately for each quadratic subfield.

## Summability

$t\mapsto S(b_t)$ is summable by `Summable.sigma`. For $R$, the indicator
of the set $\{(t,a):a\in\operatorname{im}\ell_{b_t}\}$ applied to the
summable family on $\Sigma_tA_{b_t}$ is summable, and by
`rationalMass_eq_indicator` its fibre sums are $R(b_t)$; `Summable.sigma`
again gives summability of $t\mapsto R(b_t)$. Hence $g$ is summable.

For $U$, `Equiv.sigmaFiberEquiv I.tr` identifies the torus points with
$\Sigma_t\{v:\mathrm{tr}\,v=t\}$, on which $U$ becomes $(t,v)\mapsto g(t)$.
Each fibre is finite with two elements, so the norms have fibre sums
$2\|g(t)\|$; since $\|g\|$ is summable (`summable_norm_iff` in the
finite-dimensional space $\mathbb C$), `summable_sigma_of_nonneg` and
`Summable.of_norm` give summability of $U$, and
$$
\sum_vU(v)=\sum_t2g(t)
$$
by `Summable.tsum_sigma` and `tsum_const`.

## The coefficient and the rearrangement

For any realizations $D$, `sl2Coefficient` applied to `(D E).data` and
`(D E).coordinates` gives
`kottwitzCoefficient = 1/4 = labesseLanglandsFactor`, i.e. the two
equalities for `(D E).iota`. Summability over the fields of
$\tfrac14\sum_zU(E,z)$ follows from `Summable.sigma` for $U$ on
`TorusPoints p`, the dependent sum over the quadratic subfields. Finally
$$
\sum_E\tfrac14\sum_zU(E,z)=\tfrac14\sum_vU(v)=\tfrac12\sum_tg(t)
=\sum_tR(b_t)-\tfrac12\sum_tS(b_t),
$$
using `Summable.tsum_sigma`, `tsum_mul_left` and `Summable.tsum_sub`. This
is the last clause of the statement.

## Sources

* Labesse and Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`,
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §5, pp. 755–756, (5.7)–(5.9): the character average and the two torus
  representatives of each stable class. The proof above follows this
  bookkeeping for arbitrary absolutely summable weights.
