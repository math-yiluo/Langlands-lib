# Separation by products of local tests

`nonstandardTensor` proves [the algebraic test criterion](NonstandardTensor.md)
`NonstandardTensorStatement`. Its application comes from Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VI.5.6 (4)–(5)
and the theorem on pp. 698–699. After fixing measures, the local matching
of stable tests induces transport on distributions with nilpotent support.
VII.9.1 (1)–(2), p. 923, describes the passage to unipotent distributions
by the exponential map. The criterion takes the local maps and the two
algebraic tensors as given. Constructing the maps and identifying the
global distributions with tensors are separate problems.

## Separation

Write $q_v$ for the projection from tests to the quotient $Q_v$ and
$M_v\subseteq Q_v^*$ for a subspace of its complex algebraic dual. By the
formula for `PiTensorProduct.dualDistrib` on pure tensors,
`productEvaluation_tprod` gives
\[
 E_f\left(\bigotimes_v d_v\right)=\prod_v d_v(q_v(f_v)).
\]

At a single place, let $W$ be the span of a finite subset of $M$.
The inclusion $W\to Q^*$ is injective. Since $W$ is finite-dimensional,
`LinearMap.flip_surjective_iff₁` makes the evaluation map $Q\to W^*$
surjective. Restrict a functional on $M$ to $W$, choose a preimage in $Q$
and lift it to a test. Thus `local_evaluation` realizes the functional
on the prescribed finite subset, even when $M$ and $Q$ are infinite-dimensional.

Choose bases $b_v$ for the $M_v$ and the resulting tensor product basis
$B$. Fix a tensor $z$ and a coordinate $i$. Only finitely many basis
tensors $B_k$ occur in the expansion of $z$. At each place $v$, choose
one test realizing the $i_v$-coordinate on all the factors $b_v(k_v)$
occurring in this finite support. The product formula gives
$E_f(B_k)=B_i^*(B_k)$ for every such $k$, where $B_i^*$ denotes the
$i$-th coordinate functional. Linearity gives $E_f(z)=B_i^*(z)$.
The family $f$ can depend on both $z$ and $i$. Applying this construction
to $z=x-y$ shows that equality on all test families forces every coordinate
of the difference to vanish. This proves `productEvaluation_ext`.

## Transport

Put $J=\bigotimes_v j_v$. For componentwise matching families $f,g$,
multiplying the assumed local pairing identities gives $E_f=E_g\circ J$
on pure tensors. Tensor product extensionality gives equality on the
whole source. Hence $Jx=y$ implies $E_f(x)=E_g(y)$ on all matches.
Conversely, given an arbitrary target family $g$, choose a source match
$f_v$ for each $g_v$. The assumed equality on matches then gives
$E_g(Jx)=E_f(x)=E_g(y)$. Separation on the target gives $Jx=y$.
