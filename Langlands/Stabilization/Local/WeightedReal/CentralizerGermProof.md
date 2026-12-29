# Projected centralizer coefficients on positive rational rays

`centralizerGerm` proves `CentralizerGermStatement`. It computes the
chamber coefficient at $\exp(H_L)$ used in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1 (2016), V.6.2,
p. 567 (4), in the function algebra of V.6.1, pp. 564–565. The scaled
centralizer roots $T$ are given in a common Euclidean space with the
ambient roots $R$. The hypotheses supply the root lines for the pole
vectors and the positive rational rays for the nonzero restrictions.
The identification with values on induced orbits in V.6.2 (3) is separate.

## Two finite sums

First fix a restriction $\beta$ to $L$. By hypothesis each $\rho(\delta)$
is a scalar multiple of $\delta$. For $\delta|_L=\beta$ its orthogonal
projection therefore belongs to $\mathbb R\beta$. The sum over this fibre,
`projectedRho` of II.1.9, p. 209 (3), lies on the same line. The lemma
`projected_scalars` gives $q_\beta$ with this sum equal to $q_\beta\beta$,
including for $\beta=0$ and for empty fibres.

Now choose $v_\beta$ among the nonzero restrictions of $R$ to $L$, with
$\beta=m_\beta v_\beta$ and $m_\beta\in\mathbb Q_{>0}$, for each distinct
nonzero restriction $\beta$ of $T$. For **any** such choice and any
admissible $q$, `rayLog` collects the terms assigned to $\alpha$ as
\[
 w_\alpha(H)=\sum_{v_\beta=\alpha}q_\beta m_\beta
 \log\left|\exp(\beta(H_L))-\exp(-\beta(H_L))\right|.
\]
Each restriction occurs once. Two distinct restrictions on the same ray
retain their respective scales inside the logarithms.

## Chambers and the regular value

Let $K\le L\le a$ be the split spaces and let $S$ be a chamber's positive
roots for the subsystem `rootsAt R K`, with chamber point $x\in L$.
The lemma `select_root` identifies the restrictions in the product of
II.1.9, pp. 210–211, with the $\beta$ for which $v_\beta\in S|_L$.
Indeed, suppose $\beta=r(e|_L)$ with $e\in S$ and $r>0$ rational. For
an ambient root $d$ lifting $v_\beta$ we have
$m_\beta\langle d,y\rangle=r\langle e,y\rangle$ for every $y\in L$.
Testing on $K$ gives vanishing there, and testing at $x$ gives positivity.
Thus $d\in S$. Conversely $v_\beta\in S|_L$ itself supplies the witness
for `centralizerPositive`.

`ray_product` groups the factors by $v_\beta$. At a spectral parameter
$\Lambda$, adding the exponents in a fibre gives
$i\Lambda(\alpha)w_\alpha(H)/2$. This is the ambient `correctionFamily`
with coefficient vector $w_\alpha(H)\alpha$ and constant base $\exp(1)$,
using the half parameter of II.1.5, p. 194. The weighted chamber sums
thus agree for every parameter, so they have the same regular value.

In `ray_value`, `germLevi` shows that `rootsAt R K` is a root set with
Levi space $L$ and central space $K$. Applying `Weighted.Expansions.rootExpansion`
to this subsystem gives `rayGramSum`, the signed-subset form of the volume
calculation in II.3.2, pp. 281–282. For $U$ the distinct nonzero restrictions
of the subsystem to $L$ and $n=\dim L-\dim K$, the result is
\[
 \sum_{B\subseteq U,\ |B|=n}
 \sqrt{\det(\langle\alpha,\alpha'\rangle)_{\alpha,\alpha'\in B}}
 \prod_{\alpha\in B}\frac{w_\alpha(H)}{2}.
\]
Both signs are included. At $K=L$ only the empty subset contributes,
with determinant and product both one.

## Regularity and logarithmic membership

`ray_form` uses `projectedCorrection_spec` to put the pullback of
$v_\beta$ in `projectedForms R a`. At a regular $H$, `ray_pair` then
gives $\beta(H_L)=m_\beta v_\beta(H_L)\ne 0$. This proves projected
regularity and identifies the logarithm at $\beta$ as a generator of
`logFunctions R a` with nonzero scale $m_\beta$. Closure under complex
linear combinations gives `ray_log_mem`. Closure under products and
finite sums gives `ray_gram_mem`, hence membership of the original
chamber value by the equality above.
