# Averaging chamber shifts in a lattice count

`ChamberAverageStatement` is a measure-theoretic lemma for varying the
cutoff in the geometric expansion. Its motivation is the signed
decomposition of Arthur, *A local trace formula* (1991), §3, (3.8),
and the lattice count at the start of §6, pp. 43–44. The averaging
argument here is internal. It concerns a family of counts and does
not give the expansion at an individual lattice parameter.

Let $T,V$ be measurable abelian groups with s-finite invariant
measures $\mu,\nu$. Countable subgroups $\Lambda,\Gamma$ have
fundamental domains $D,E$ of finite measure, with $D$ measurable and
$\nu(E)>0$. For each index $w$ in a finite set $W$, let
$p_w:T\to V$ be a measurable surjective homomorphism sending
$\Lambda$ into $\Gamma$.

Suppose a measurable set $B\subset V$ of finite measure has a finite
indicator decomposition $1_B=\sum_{i\in I} b_i$ into real functions.
Each $i$ has its own permutation $\sigma_i$ of $W$. Assume that for
$t\in D$ and $w\in W$ the finite set $A_w(t)\subset\Gamma$ satisfies
$$
1_{A_w(t)}(y)=\sum_{i\in I} b_i(y+p_{\sigma_i(w)}(t))
\qquad(y\in\Gamma).
$$
Then the total count is integrable over $D$ and
$$
\int_D \sum_{w\in W}|A_w(t)|\,d\mu(t)
  = |W|\,\mu(D)\,\frac{\nu(B)}{\nu(E)}.
$$
The finite sum over $W$ is essential to the formulation. No
measurability or integrability of individual signed summands is
required. In the chamber interpretation $i$ labels a cone and the
permutation changes the choice of Weyl translate of the shift. The
two indicator identities and the compatibility with the subgroups
are explicit hypotheses.
