# Normalization on the fixed connected residual classes: proof

`Langlands.Endoscopy.Tempered.residualNormalization` proves
[`ResidualNormalizationStatement`](ResidualNormalizationStatement.md) in all ten of
its universe parameters `u v w i g r o a j t`, for the type exactly as stated there.
The sources and the meaning of the hypotheses are on the statement page. This page
describes the Lean proof.

## Notation

Keep the notation of [`ResidualTransferProof`](ResidualTransferProof.md): $x$ is the
key of the statement, with $x.G$ the residual index of the proper Levi $M$ of $G$,
of positive standard degree, tempered and with Arthur element $s_\psi = 0$. Write
$X$ for the full residual group `(B.group x).X`, $H$ for its identity subgroup
`residualGroup B x`, $\pi_b$ for `packetRep B x b`, $\langle b, s\rangle$ for
`B.sign x b s` and $e$ for `ECR.Kind.index` of the kind of the group. For an
occurrence $b$ and a summand $k$ of its restriction to $H$, write $j_{b,k}$ and
$q_{b,k}$ for the equivariant inclusion `R.inc b k` and projection `R.proj b k`.

The realization hypothesis supplies, for every class $d$, an occurrence $b$ and a
summand $k$ with tag `some d` and $q_{b,k} j_{b,k} = \mathrm{id}$. For this pair,
`ResidualRestriction.fixed` gives an $H$-equivalence $E : \sigma_{b,k} \simeq \rho_d$
and a scalar $\delta$ with
$$
\langle b, s\rangle\,\delta = p_d, \qquad
E\,\bigl(q_{b,k}\,\pi_b(\epsilon)\,j_{b,k}\bigr)\,E^{-1} = \delta\,T_d .
$$

## Step 0: ECR2 at the residual key

`Classification.standardDescent` gives `M.residual.Smaller G`. With
`x.G = M.residual`, the ECR2 hypothesis of the statement applies at $x$.

## Step 1: the index

The field `PacketTable.components` of the table identifies the index of the identity
subgroup with `ECR.Kind.index` at every group of positive standard degree. The group
of $x$ is `(B.P x).group`, and `PacketTable.group_eq` rewrites its index to `x.G`,
whose degree is positive by hypothesis. This is the first conclusion.

## Step 2: the matched distribution

The weight `residualWeight B x R d` is by definition the weight $c_d$ of
[`ResidualTransferStatement`](ResidualTransferStatement.md). Hence the second
conclusion is `residualTransfer` applied to the same data and to the given match.

## Step 3: the weights are nonzero

`ECR.Kind.index` is $2$ on the even orthogonal row and $1$ elsewhere, so its inverse
in $\mathbb C$ is nonzero. The number of pairs $(b,k)$ tagged `some d` is the cast
to $\mathbb C$ of the corresponding sum of natural numbers. A sum of natural numbers
vanishes only if each term does (`Finset.sum_eq_zero_iff`), and the term at the pair
from the realization hypothesis is $1$. So the count is nonzero, and so is the
product `residualWeight B x R d`.

## Step 4: Whittaker functionals, trivial residual action

Let $\epsilon = 1$, with a label on `ConnectedElements B x` satisfying
`Generic.SmoothStrong U χ ρ label` and agreeing with the full pairing on tagged
summands. Since $\pi_b(1)$ is the identity and $q_{b,k}j_{b,k} = \mathrm{id}$, the
block is the identity, and `LinearEquiv.conj_id` turns the relation from
`ResidualRestriction.fixed` into $\mathrm{id} = \delta\,T_d$.

Let $\ell$ be a $(U,\chi)$-equivariant functional on $\rho_d$. If $\ell = 0$ there is
nothing to prove. Otherwise $\ell$ and $0$ are distinct elements of the space of
functionals, which is therefore nontrivial, so $d$ is generic. The uniqueness clause
of `Generic.Strong` identifies $d$ with its generic member $a_0$, whose label is $1$
at every argument, in particular at the representative $s_0$. The agreement of the
label with the pairing at the tagged pair $(b,k)$ gives $\langle b, s\rangle = 1$.
Hence $p_d = \delta$ and $p_d T_d = \delta T_d = \mathrm{id}$, so
$\ell \circ (p_d T_d) = \ell$.

## Step 5: Whittaker functionals, outer involution

In the second alternative the hypotheses give a subgroup $N$ of $X$ with character
$\psi$, a homomorphism $h : N \to U$ with $h(n) = n$ in $X$ and
$\chi(h(n)) = \psi(n)$, the detecting tests `DetectsOuterGeneric B x D s ε N ψ` and
exactly two occurrences with nonzero $(N,\psi)$-functionals.

Let $\ell$ be a $(U,\chi)$-equivariant functional on $\rho_d$ and put
$\ell' = \ell \circ E \circ q_{b,k}$, a functional on $\pi_b$. It is
$(N,\psi)$-equivariant: for $n \in N$, $\pi_b(n)$ is the restricted representation at
$h(n) \in H$, and
$$
\ell'(\pi_b(n)v) = \ell\bigl(E\,\sigma_{b,k}(h(n))\,q_{b,k}v\bigr)
  = \ell\bigl(\rho_d(h(n))\,E\,q_{b,k}v\bigr) = \chi(h(n))\,\ell'(v) = \psi(n)\,\ell'(v),
$$
using that $q_{b,k}$ and $E$ intertwine. `outerPairing`, applied with the ECR2 of
Step 0 and the hypotheses of the second alternative, gives
$\ell' \circ (\langle b, s\rangle\,\pi_b(\epsilon)) = \ell'$.

Evaluate this at $j_{b,k}E^{-1}w$ for $w$ in the space of $\rho_d$. On the right,
$q_{b,k}j_{b,k} = \mathrm{id}$ gives $\ell(E E^{-1} w) = \ell(w)$. On the left, the
relation from `ResidualRestriction.fixed` (via `LinearEquiv.conj_apply_apply`) gives
$$
\langle b, s\rangle\,\ell\bigl(E\,q_{b,k}\,\pi_b(\epsilon)\,j_{b,k}E^{-1}w\bigr)
  = \langle b, s\rangle\,\delta\,\ell(T_d w) = p_d\,\ell(T_d w).
$$
Hence $\ell(p_d T_d w) = \ell(w)$ for every $w$.

## Hypotheses used

The index comparison uses only `PacketTable.components`, `PacketTable.group_eq` and
the positive degree. The matched distribution uses exactly the hypotheses of
`residualTransfer`. Nonvanishing and the Whittaker conclusion use only one realizing
pair $(b,k)$ for each $d$. In the first alternative the equation $s_0 = s$ and the
first clause of `Generic.Strong` (that the member $a_0$ is generic) are not used, and
no value of the label at other representatives is needed. In the second alternative
the conclusion of `outerPairing` is used only at the occurrence $b$ of the realizing
pair. Neither alternative uses a relation between $T_d$ and the automorphism
$\theta$, or the field `ResidualRestriction.acts`.
