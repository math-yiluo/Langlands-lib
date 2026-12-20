# Residual transfer in the product coordinates of a proper Levi: proof

`Langlands.Endoscopy.Tempered.residualSlot` proves
[`ResidualSlotStatement`](ResidualSlotStatement.md) in all twelve of its universe
parameters `u v w i g r o a j t m y`, for the type exactly as stated there. The
sources and the meaning of the hypotheses are on the statement page: AGIKMS, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Lemma 6.3.1(1), pp. 106–107, with the grouping of fixed
occurrences of §D.2, pp. 181–182. This page describes the Lean proof.

The slot is a group $H$ with Haar measure $\mu$, automorphism $\eta$, Whittaker
subgroup $N$ and character $\psi$, admissible representations $\pi_d$ indexed by a
finite type $J$, weights $c_d$ and a relation `Match` between tests and values. The
proof splits along the two alternatives of `IsResidualSlot`.

## Degree zero

Here $H$ and $J$ are subsingletons, $J$ is nonempty, each $\pi_d$ has dimension one
with $c_d = 1$, and $f$ matches $z$ exactly when $z = \int_H f\,d\mu$.

* Totality: $f$ matches $\int_H f\,d\mu$.
* Nonvanishing: $c_d = 1$.
* Take $p_d = 1$ and for $T_d$ the identity of the space of $\pi_d$. It intertwines
  $\pi_d$ with $\pi_d\circ\eta$ because $\eta(h) = h$ in a subsingleton group.
* Character sum: since $J$ has the single element $d_0$, `Fintype.sum_subsingleton`
  reduces the sum to $c_{d_0}\cdot 1\cdot\operatorname{tr}(\pi_{d_0}(f)\circ
  \mathrm{id})$. By `twistedDistribution_one` this is the ordinary character
  `Character.distribution`. The auxiliary lemma
  `distribution_eq_integral_of_subsingleton` computes it. Every $\pi(g)$ is the
  identity, since $g = 1$. For each coordinate functional $L$ of a basis,
  `Hecke.integratedAction_dual` gives
  $L(\pi(f)v) = \int f(g)\,L(\pi(g)v)\,d\mu = \bigl(\int f\,d\mu\bigr)L(v)$, so
  $\pi(f) = \bigl(\int f\,d\mu\bigr)\cdot\mathrm{id}$. In finite dimension the
  finite-rank trace is the ordinary trace (`FiniteRankEnd.trace_eq_ambient`), and
  $\operatorname{tr}(\mathrm{id})$ is the dimension $1$. So the sum is
  $\int f\,d\mu = z$.
* Whittaker functionals: $\ell\circ(1\cdot\mathrm{id}) = \ell$.

## Positive degree

The second alternative supplies a key $x$, a component element $s$, an element
$\epsilon$, a Haar measure $\nu$ on the identity subgroup `residualGroup B x`, a
topological group isomorphism $\beta : H \to$ `residualGroup B x` with
$\mu\circ\beta^{-1} = \nu$ and $\beta\circ\eta = \theta\circ\beta$, representations
$\rho_d$ of the identity subgroup with equivalences $e_d : \pi_d \simeq \rho_d\circ\beta$,
units $p_d$, extensions $T_d$ of $\theta$, a restriction datum $R$, a residual
Whittaker datum $(U,\chi)$ and a homomorphism `axis` $: U \to N$ with
$\beta(\mathrm{axis}(u)) = u$ and $\psi(\mathrm{axis}(u)) = \chi(u)$. It also gives
$c_d$ = `residualWeight B x R d`, totality of `ResidualMatch`, and the identification
of `Match f z` with `ResidualMatch` at the test $f\circ\beta^{-1}$.

The equation $\mu\circ\beta^{-1} = \nu$ is substituted, so $\nu$ becomes the
pushforward `μ.map β`. Then `residualNormalization` applies to $x$, $s$, $\epsilon$,
`μ.map β`, $\rho$, $p$, $T$, $R$, $U$, $\chi$, with the realization hypothesis and the
two alternatives exactly as supplied. It gives, for the residual coordinates,
$$
\sum_d \mathrm{residualWeight}_d\,p_d\,
  \operatorname{tr}\bigl(\rho_d(f')\,T_d\bigr) = z
\quad\text{whenever } f' \text{ has } \texttt{ResidualMatch} \text{ value } z,
$$
the nonvanishing of each `residualWeight B x R d`, and
$\ell'\circ(p_d T_d) = \ell'$ for every $(U,\chi)$-equivariant functional $\ell'$ on
$\rho_d$.

* Totality: a test $f$ of $H$ has a `ResidualMatch` value at $f\circ\beta^{-1}$, and
  that value matches $f$.
* Nonvanishing: $c_d$ = `residualWeight B x R d`, which is nonzero.
* The units are the given $p_d$. The extension is
  `extensionTransport β e_d T_d`, the operator $T'_d = e_d^{-1}\,T_d\,e_d$. It
  intertwines $\pi_d$ with $\pi_d\circ\eta$: for $h \in H$,
  $$
  e_d^{-1}T_d e_d\,\pi_d(h)
    = e_d^{-1}T_d\,\rho_d(\beta h)\,e_d
    = e_d^{-1}\rho_d(\theta\beta h)\,T_d e_d
    = e_d^{-1}\rho_d(\beta\eta h)\,T_d e_d
    = \pi_d(\eta h)\,e_d^{-1}T_d e_d .
  $$
  `extensionTransport_toLinearMap` identifies $T'_d$ with the conjugate of $T_d$ by
  the equivalence $e_d^{-1} : \rho_d\circ\beta \simeq \pi_d$.
* Character sum: let $f$ match $z$, and rewrite $z$ by the identity of
  `residualNormalization` at $f\circ\beta^{-1}$. Term by term, after $c_d$ =
  `residualWeight B x R d`, it remains to show
  $$
  \operatorname{tr}_\mu\bigl(\pi_d(f)\,T'_d\bigr)
    = \operatorname{tr}_\mu\bigl((\rho_d\circ\beta)(f)\,T_d\bigr)
    = \operatorname{tr}_{\mu\circ\beta^{-1}}\bigl(\rho_d(f\circ\beta^{-1})\,T_d\bigr).
  $$
  The first equality is `twistedDistribution_eq_of_equivalent` for the equivalence
  $e_d^{-1}$; the second is `twistedDistribution_comp_equiv` for $\beta$. The pulled
  back representation $\rho_d\circ\beta$ is admissible by
  `isAdmissible_comp_continuousMulEquiv`.
* Whittaker functionals: let $\ell$ be an $(N,\psi)$-equivariant functional on
  $\pi_d$, and put $\ell' = \ell\circ e_d^{-1}$ on the space of $\rho_d$. It is
  $(U,\chi)$-equivariant: for $u \in U$, $u = \beta(\mathrm{axis}(u))$ and
  $$
  \ell'(\rho_d(u)v) = \ell\bigl(e_d^{-1}\rho_d(\beta\,\mathrm{axis}(u))v\bigr)
    = \ell\bigl(\pi_d(\mathrm{axis}(u))\,e_d^{-1}v\bigr)
    = \psi(\mathrm{axis}(u))\,\ell'(v) = \chi(u)\,\ell'(v).
  $$
  Evaluating $\ell'\circ(p_dT_d) = \ell'$ at $e_d w$ gives
  $\ell(p_d\,e_d^{-1}T_d e_d w) = \ell(e_d^{-1}e_d w) = \ell(w)$, which is
  $\ell\circ(p_dT'_d) = \ell$.

## Hypotheses used

In degree zero the equation `M.residual.degree = 0` is not used; only the
subsingleton conditions, the dimension and weight conditions and the description of
`Match` enter. In positive degree the field `(B.P x).sArthur = 0`, the Haar
measure equation for $\nu$ and the remaining hypotheses are passed to
`residualNormalization`; the index conclusion of `residualNormalization` is not
needed. The ECR2 and `TensorRelation` hypotheses of the statement are used only
through `residualNormalization`.
