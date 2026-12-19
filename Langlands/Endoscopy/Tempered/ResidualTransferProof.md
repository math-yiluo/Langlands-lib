# The residual ECR2 identity split over connected constituents

`Langlands.Endoscopy.Tempered.residualTransfer` proves
[`ResidualTransferStatement`](ResidualTransferStatement.md) in all ten of its
universe parameters `u v w i g r o a j t`, for the type exactly as stated there.
The sources and the meaning of the hypotheses are on the statement page. This
page describes the Lean proof.

## Notation

Let $x$ be the key of the statement, with $x.G$ the residual index of the proper
Levi $M$ of $G$, tempered, and with Arthur element $s_\psi = 0$. Write $X$ for the
full residual group `(B.group x).X` with its Haar measure $\mu$, $H$ for its open
identity component `residualGroup B x` and $\nu = \mu|_H$. For an occurrence $b$ of
the packet `B.packet x` write $\pi_b$ for `packetRep B x b`, $\Theta_b$ for its
character `(B.group x).theta`, and $\langle b, s\rangle$ for `B.sign x b s`. Let
$e$ be `ECR.Kind.index` of the kind of the group, so that the packet distribution
`B.S.distribution (B.P x) (B.packet x) s` is
$$
\Theta^s(\varphi) = e^{-1}\sum_b \langle b, s + s_\psi\rangle\,\Theta_b(\varphi).
$$
For a representation $\tau$ of $H$ and an operator $A$, $\operatorname{tr}_\tau(A)$
denotes `BaseChange.twistedDistribution ν τ _ A`.

## Step 1: the degree decreases

`Classification.standardDescent` gives `M.residual.Smaller G`. With
`x.G = M.residual`, both hypotheses of the statement apply at $x$: ECR2 for every
$s$ and the tensor relation `ECR.Parabolic.TensorRelation` at every allowed size
other than one.

## Step 2: each matched test gives the packet distribution

Unpacking `ResidualMatch` gives finitely many coefficients $c_k$, supported full
tests $\varphi_k$, sizes $m_k$ and endoscopic tests $h_{k,1},\dots,h_{k,m_k}$ with
$\varphi_k$ matching $\sum_l h_{k,l}$, together with
$\mathrm{cosetTest}\,\epsilon\,f = \sum_k c_k\varphi_k$ and
$\sum_k c_k\sum_l \mathrm{value}(h_{k,l}) = z$. For every $k$,
$$
\textstyle\sum_l \mathrm{value}(h_{k,l}) = \Theta^s(\varphi_k).
$$
If $m_k = 1$, `Fin.sum_univ_one` turns `MatchesSum` into `Matches` for the single
pair $h_{k,0}$ and the sum into its value, and ECR2 at $x$ and $s$ gives the
identity. Otherwise $m_k$ is allowed, and `TensorRelation` at the size $m_k \ne 1$
is this identity for supported tests.

## Step 3: linearity

Each $\Theta_b$ is a linear functional on Schwartz–Bruhat functions, and
$s + s_\psi = s$, so the pairing in $\Theta^s$ is $\langle b, s\rangle$. Hence
$$
z = \sum_k c_k\,\Theta^s(\varphi_k)
  = e^{-1}\sum_b \langle b, s\rangle\,
    \Theta_b\bigl(\mathrm{cosetTest}\,\epsilon\,f\bigr).
$$

## Step 4: restriction to the coset and diagonal blocks

By `BaseChange.twistedDistribution_one` the character $\Theta_b$ is the twisted
distribution with operator $1$. `cosetRestriction` with $A = 1$ and $r = \epsilon$,
using the admissibility of $\pi_b|_H$ supplied by `ResidualRestriction.adm` and
$\nu = \mu|_H$, gives
$\Theta_b(\mathrm{cosetTest}\,\epsilon\,f) = \operatorname{tr}_{\pi_b|_H}(\pi_b(\epsilon))(f)$.
The equivariant inclusions $j_{b,k}$ and projections $q_{b,k}$ of the resolution
satisfy $\sum_k j_{b,k} q_{b,k} = \mathrm{id}$, so
`BaseChange.twistedDistribution_eq_sum_diagonal` gives
$$
\Theta_b(\mathrm{cosetTest}\,\epsilon\,f)
  = \sum_{k} \operatorname{tr}_{\sigma_{b,k}}\bigl(q_{b,k}\,\pi_b(\epsilon)\,j_{b,k}\bigr)(f).
$$

## Step 5: the tagged blocks

Fix $b$ and $k$. If the tag is `none`, the block $q_{b,k}\pi_b(\epsilon)j_{b,k}$ is
zero, and its twisted distribution is zero by `BaseChange.twistedDistribution_smul`
with the scalar $0$. If the tag is `some d`, `ResidualRestriction.fixed` supplies an
equivalence $E:\sigma_{b,k}\simeq\rho_d$ and a scalar $\delta$ with
$\langle b, s\rangle\delta = p_d$ and $E\,(q_{b,k}\pi_b(\epsilon)j_{b,k})\,E^{-1} = \delta T_d$.
`BaseChange.twistedDistribution_eq_of_equivalent` transports the trace along $E$,
and `twistedDistribution_smul` takes out $\delta$:
$$
\langle b, s\rangle\operatorname{tr}_{\sigma_{b,k}}\bigl(q_{b,k}\pi_b(\epsilon)j_{b,k}\bigr)(f)
  = \langle b, s\rangle\,\delta\,\operatorname{tr}_{\rho_d}(T_d)(f)
  = p_d\operatorname{tr}_{\rho_d}(T_d)(f).
$$
In both cases the left side equals
$\sum_{d} [\mathrm{tag}(b,k) = d]\; p_d \operatorname{tr}_{\rho_d}(T_d)(f)$.

## Step 6: collecting the classes

Steps 3 to 5 give
$$
z = e^{-1}\sum_b\sum_k\sum_d [\mathrm{tag}(b,k) = d]\;p_d\operatorname{tr}_{\rho_d}(T_d)(f).
$$
Exchanging the finite sums puts the sum over $d$ outside. The coefficient of
$p_d\operatorname{tr}_{\rho_d}(T_d)(f)$ is then $e^{-1}$ times the number of pairs
$(b,k)$ tagged `some d`, which is the weight $c_d$ of the statement.

## Hypotheses used

Every occurrence $b$ and every summand $k$ of its resolution is counted
separately, so a class tagged several times receives the corresponding multiple,
and a summand tagged `none` contributes nothing. The proof uses no irreducibility,
no linear independence of characters and no compatibility between the operators
$T_d$ and the automorphism $\theta$. The field `ResidualRestriction.acts` and the
intertwining property of $T_d$ are not used. ECR2 and the tensor relations are used
only at $x$, at the given $s$ and at the sizes $m_k$ that occur in the match.
