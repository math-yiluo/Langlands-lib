# Weighted transfer and character vanishing

`descentTransfer` proves [DescentTransferStatement](DescentTransfer.md).
It starts with the summands of (4) in C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.7.8,
pp. 894–899 (`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The matching data and their local laws, separation by the base rows,
character compatibility, the indexing bijection and the representative
and character evaluations are hypotheses.

## The character on the quotient

Apply [descentProjection](DescentProjectionProof.md) to
$\omega_1,\omega_2,1$. Compatibility on the pairwise groups, as in (2),
gives a unique continuous character $\eta$ on $Q_\infty$ satisfying
$$
 \eta(\pi(x_1,x_2,x_3))=\omega_1(x_1)\omega_2(x_2).
$$
Indeed, `combine` has third factor one. Any character satisfying all the
conclusions has this same pullback, which also proves uniqueness in the
full statement.

## The weighted term

Fix $d\in D$. Write $h,s$ for the weights of the term and the base,
$i,g$ for the two character values at $V$, and $i_0,g_0$ for the
corresponding products outside $V$. Let $v_d,v_\star$ be the two
unweighted classes in the common stable quotient. The lemma `term_eq`
uses [descentRows](DescentRowsProof.md) to obtain
$v_d=(c i^{-1}g^{-1})\,v_\star$. Here $c$ is `outside.change`, which
[descentFactors](DescentFactorsProof.md) evaluates as
$s h^{-1} i_0^{-1}g_0^{-1}$. Combining the scalar actions and cancelling
in $\mathbb C^\times$ gives `scalar_identity`,
$$
 h(s h^{-1} i_0^{-1} g_0^{-1} i^{-1}g^{-1})
 = \big((i i_0)(g g_0)\big)^{-1}s.
$$
By the hypotheses on $r_d$, its image is $q_\infty(e(d))$ and the first
two characters evaluate to $i i_0$ and $g g_0$. Thus the weighted classes
$z_d=h v_d$ and $z_\star=s v_\star$ satisfy (5) on p. 896,
$$
 z_d=\eta(q_\infty(e(d)))^{-1} z_\star.
$$

## Reindexing and vanishing

`Fintype.sum_equiv` reindexes the terms by $e:D\simeq U$, and
`Finset.sum_smul` gives
$$
 \sum_{d\in D}z_d=\left(\sum_{u\in U}\chi(u)^{-1}\right) z_\star,
 \qquad \chi=\eta\circ q_\infty.
$$
If $\chi\ne 1$, the homomorphism $U\to\mathbb C$ obtained by composing
$\chi^{-1}$ with `Units.coeHom ℂ` is nontrivial. Otherwise, equality of
the complex values would give $\chi(u)^{-1}=1$ in the units for every
$u$, hence $\chi=1$. The lemma `character_sum` now applies Mathlib's
`sum_hom_units_eq_zero` to this homomorphism. The scalar sum vanishes,
so the weighted sum is zero as in the lemma on p. 895.
