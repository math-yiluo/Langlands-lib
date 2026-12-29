# Isotypic projectors between two averages

Let $G$ be profinite of invertible pro-order in the field $k$.
Write $e_A$ for the normalized average over the closure of $A$.
A `Pair` for a continuous homomorphism $\iota:L\to G$ supplies two
subgroups $U,V$ normalized by $\iota(L)$. Write $RN$ for the image
of $e_U e_V$ on a smooth $G$-representation $N$. For a simple
$G$-representation $T$, let $p_T$ be the canonical projector on
the $T$-isotypic component of $N$.

* If $RT=0$, `avg_typeProjector_avg_zero` gives $e_U p_T e_V=0$.
  Indeed, $p_T$ commutes with $e_V$ by equivariance. Its range is
  the sum of the images of the intertwiners $T\to N$. Naturality of
  the map onto the restriction image shows that $e_U e_V$ kills
  each of these images.

For the remaining results suppose also that $L$ is profinite of
invertible pro-order in $k$, that $U,V$ are closed, and that
$(u,l,v)\mapsto u\iota(l)v$ is bijective. For a simple $L$-module
$M$, write $q_M$ for its isotypic projector on **all** of $N$
with the action pulled back along $\iota$.

* For parahoric induction $I$, `avg_ind_typeProjector_avg` gives
  $$
  e_U p_{IM} e_V = e_U q_M e_V.
  $$
  Both projectors commute with $e_V$. For $q_M$ this uses that
  $e_V$ intertwines the pulled back action, since $\iota(L)$
  normalizes $V$. Write $P:N\to RN$ for the map onto the image.
  By `project_typeProjector`, $P p_{IM}$ is $P$ followed by the
  $M$-projector on $RN$. Naturality of this projector for the
  $L$-map $P$ identifies the composite with $P q_M$.
  Including $RN$ in $N$ proves the formula.
* If $RT\ne0$, then $RT$ is simple and `recoveryIso` identifies
  $I(RT)$ with $T$. Isomorphic simple modules give the same
  canonical projector by `SmoothMaschke.projector_eq_of_equiv`.
  Thus `avg_typeProjector_avg` gives $e_U p_T e_V=e_U q_{RT} e_V$.

These are pointwise equalities on arbitrary smooth $N$. The comparison
is motivated by Crisp, Meir and Onn, *A variant of Harish-Chandra
functors*, arXiv:1607.04486v1, Theorem 2.20(6), pp. 12–13, which states
proportionality of operators on the complex Hecke algebra. The
normalization here uses the identities on the respective isotypic
components and gives equality directly, without character formulas
or a splitting field.
