# Evaluation at the identity for induction in stages

`TwistedStagesStatement` is an internal transitivity lemma for the
normalized section model `Induces`. Its purpose is to compare the
integrated test operators in the two orders of induction in the descent
formula of Waldspurger, *La formule des traces locale tordue*,
arXiv:1205.1100v2, §5.4 (iv). It is derived from the model and uses
explicit compatibility hypotheses.

Let $Q$ induce from $\tilde N$ to $\tilde M$, $L$ from $\tilde M$ to
$\tilde G$, and $P$ from $\tilde N$ to $\tilde G$. Assume
`SameComposite P L Q` and `RadicalProduct P L Q`. Write $\chi_L$,
$\chi_Q$ and $\chi_P$ for the `inducingFactor` functions at parameters
$s,\nu,\mu$, respectively. Denote the corresponding `twistedFactor`
functions by $b_L,b_Q,b_P$. These include the full square root of the
twisted modulus, whereas $\chi$ uses its ratio to the value at one.

`StageNormalization` says that $\chi_L$ preserves one and multiplication,
and that
$$
 \chi_L(i_Q(n)u)\chi_Q(n)=\chi_P(n)\quad(u\in U_Q),\qquad
 b_L(j_Q(1))b_Q(1)=b_P(1).
$$
In particular the scalar comparison at the twisted origin uses the
actual point $j_Q(1)$ in $\tilde M$.

For a tempered representation $\pi$ of $\tilde M$, `InnerModel`
specifies a linear equivalence $T$ from its space to the $Q$ sections
of $\tau$ at $\nu$. It intertwines ordinary translation and gives the
twisted action at $j_Q(1)$ after evaluation at one. Given both outer
induction actions, the conclusion supplies a linear equivalence $A$
of their compact models such that
$$
 (R_2(\mu)Af)(x)=T((R_1(s)f)(x))(1).
$$
It intertwines the actions of the group and the twisted origins.
Consequently it conjugates the integrated operators for all compact
smooth tests with the prescribed ambient measure. This statement does
not identify standard intertwining integrals or their weighted limits.
