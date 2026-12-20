# Intrinsic traces of the simultaneous test operators

`Langlands.Endoscopy.Tempered.SimultaneousTraceStatement` identifies the
matrix calculation of [SimultaneousTestsStatement](SimultaneousTestsStatement.md)
with the finite-rank trace on the representation spaces. It concerns the
operator term in the product calculation directly after Arthur (6.4.2) and
in Mok (7.4.7)–(7.4.8). This is an internal justification of the finite
matrix realization of those terms.

## One place

In a `Simultaneous.Model` let $A=R\circ\pi(p)$, with $\pi(p)$ denoting the
supplied `action p`. The space $V$ may be infinite-dimensional. For the
chosen trace coordinates $(b_j,\lambda_j)$, the block has entries

$$
  B_{jk}=\int_G p(y)\lambda_j(R\pi(y)b_k)\,d\mu(y).
$$

Here $p(y)$ means the realized test `H.eval p y`. `Model.image` gives the
finite reconstruction of $At$ on the $b_j$ for every $t\in V$.
`Model.integrated` identifies the tested matrix coefficient integrals with
$\lambda_j(At)$ and `Model.integrable` supplies their integrability.

`HasFiniteTrace A z` asserts that $A$ underlies an element of
`Langlands.finiteRankEnd V` of trace $z$. It also asserts that for **any**
finite families $u_j,\ell_j$ of vectors and linear forms with
$At=\sum_j\ell_j(At)u_j$ for all $t$, the sum $\sum_j\ell_j(Au_j)$ is $z$.
These families can have different lengths and need only reconstruct the
image. The first conclusion takes $z=\operatorname{tr}(B)$.

## A finite set of places

Fix a family $D$, a component $i$, a source $m$ and a finite exceptional
set $T$. Use exactly the places $J=\{u\}\sqcup S\sqcup A_\infty\sqcup T$
of `D.blocks i m T`. At each place $v$, `D.evaluations i m T` selects the
representation and operators at the localization of the normalizer lift
of $i$, the realized source test $p_v$, and the Haar measure $\mu_v$.
Its scalar integrand is

$$
  h_v(y) = p_v(y)\sum_j \lambda_{vj}(R_v\pi_v(y)b_{vj}).
$$

This is a finite sum of tested coefficients. No pointwise trace of
$R_v\pi_v(y)$ is required. The second conclusion `TensorTrace` gives
three assertions with $z=$ `D.operator i m T`.

1. On $\bigotimes_{v\in J}V_v$, the endomorphism
   $(\bigotimes_v R_v)\circ(\bigotimes_v\pi_v(p_v))$ has `HasFiniteTrace`
   with value $z$. This includes arbitrary finite coordinate changes on
   the tensor space.
2. One may also replace all local blocks before taking the tensor matrix.
   `Evaluation.Presents` requires reconstruction of the local image and
   entries $\ell_j(R_v\pi_v(p_v)u_k)$ at each place. The trace of the new
   tensor matrix is still $z$.
3. If all $\mu_v$ are $\sigma$-finite, the product of the $h_v$ is integrable
   for the product measure and
   $$
      z=\int_{\prod_{v\in J}G_v}\prod_{v\in J} h_v(y_v)\,d(\bigotimes_v\mu_v)(y).
   $$

The trace assertions require no $\sigma$-finiteness. These three conclusions
apply at each finite level before matching tests or imposing a basic
function away from $T$.

## Enlarging the exceptional set

For a simultaneous test `q : D.Test`, the last clause identifies the same
three expressions on **any** $T\supseteq$ `q.extra` with the single
`D.comparison.operatorTerm i q`. It requires trace one for the basic
operator at each newly inserted place for this component. These are the
corresponding instances of `Family.Inputs.unitOp`. There is no requirement
that a retained ramified factor be a unit.

For the application one must identify the global normalized operator
and test action with the prescribed tensors, including the pairing weights
in each $R_v$. The result does not construct these local data or identify
the trace of a completed infinite tensor. It assumes no comparison between
stable and operator distributions.

## Sources

* J. Arthur, *The Endoscopic Classification of Representations*, §6.4,
  pp. 331–333, (6.4.2)–(6.4.3), `arthur-2013-endoscopic-classification`,
  SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* C. P. Mok, *Endoscopic Classification of Representations of Quasi-Split
  Unitary Groups*, arXiv:1206.0882v5, §7.4, pp. 203–204, Proposition 7.4.1
  and (7.4.7)–(7.4.8), `mok-1206-0882-v5`, SHA-256
  `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
