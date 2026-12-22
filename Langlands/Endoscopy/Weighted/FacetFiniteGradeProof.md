# Finiteness of the common Lie grade

`finiteGrade` proves [FiniteGradeStatement](FacetDescent.md): for every
`Transport` $t$, every rational position $v$ and every rational depth $d$,
the additive subgroup `t.grade v d` of
[Residues](FacetReduction.md)
$= \operatorname{Hom}_{\mathbb Z}(X^*,\bar k)\times\bar k^{R}$ is finite.
No realization of $t$ is assumed. Only one tame operator is used: its
residue part is the Frobenius and its inertia part is trivial.

## A semilinear finiteness lemma

`finite_setOf_linear_eq_semilinear` concerns a field $K$, a
finite-dimensional $K$-vector space $V$ and a ring endomorphism $\varphi$ of
$K$ with finitely many fixed points. Let $\Psi\colon V\to V$ be injective and
$K$-linear. Let $\Gamma\colon V\to V$ be additive with
$\Gamma(cw)=\varphi(c)\Gamma(w)$. Then the set
$$
  S=\{w\in V:\ \Psi w=\Gamma w\}
$$
is finite.

The proof chooses, by `exists_linearIndependent`, a $K$-linearly
independent subset $b\subseteq S$ with the same $K$-span as $S$. It is
finite because $V$ is finite-dimensional (`LinearIndependent.finite`). Let
$w\in S$ and write $w=\sum_{i\in b}c_i\,i$ with $c_i\in K$
(`Submodule.mem_span_iff_of_fintype`). Since every $i\in b$ lies in $S$,
$$
  \Psi\Bigl(\sum_i\varphi(c_i)\,i\Bigr)=\sum_i\varphi(c_i)\,\Gamma(i)
  =\Gamma\Bigl(\sum_i c_i\,i\Bigr)=\Gamma w=\Psi w .
$$
Injectivity of $\Psi$ gives $w=\sum_i\varphi(c_i)\,i$. Linear independence of
$b$ then gives $\varphi(c_i)=c_i$ for all $i$. Fix such a coordinate vector
for every $w\in S$. The resulting map from $S$ to the functions from $b$ to
the fixed points of $\varphi$ is injective, because $w$ is the sum given by
its coordinates. Its target is finite. Hence $S$ is finite.

The proof uses the independence over $K$ of a family that is chosen in $S$
and spans $S$. It does not use the minimal-relation argument. That argument
shows that every family in $S$ independent over the fixed field stays
independent over $K$.

## The Frobenius of the residue field

Write $q=|k|$. `finite_frobenius_fixed` shows that
`FiniteField.frobeniusAlgEquivOfAlgebraic k (AlgebraicClosure k)`, which is
$z\mapsto z^q$, has finitely many fixed points in $\bar k$. They are roots of
$X^q-X$. This polynomial is nonzero because $q>1$
(`FiniteField.X_pow_card_sub_X_ne_zero`), and `Polynomial.finite_setOfPred_isRoot`
applies.

## Application to the grade

`onGrade_mul` records that every tame operator $\tau=(\gamma,\zeta)$ acts
semilinearly on each graded line. For every rational index $s$,
$$
  \tau_s(cz)=\gamma(c)\,\tau_s(z),
$$
because `TameOperator.onGrade` multiplies $\gamma(z)$ by the scalar
`τ.multiplier s`.

In `finiteGrade` let $\tau_0=(\gamma,1)$. Here $\gamma$ is the Frobenius
above and $1$ is the unit of `TameRoots`. Put $W=$ `t.weight τ₀`,
$\sigma=$ `t.index τ₀` and $u_a=$ `t.residue τ₀ a`, and write
$d_a=d-v(\alpha_a)$ (`rootDepth`). On
$V=\operatorname{Hom}_{\mathbb Z}(X^*,\bar k)\times\bar k^{R}$ define
$$
  \Psi(Y,z)=(Y\circ W,\ (z_{\sigma a})_a),\qquad
  \Gamma(Y,z)=\bigl(\tau_{0,d}\circ Y,\ (u_a\,\tau_{0,d_a}(z_a))_a\bigr).
$$
The map $\Psi$ is $\bar k$-linear. It is injective because $W$ is a linear
equivalence and $\sigma$ is a permutation, so evaluating at
$W^{-1}\chi$ and $\sigma^{-1}a$ recovers $Y$ and $z$. The map $\Gamma$ is
additive and, by `onGrade_mul`, semilinear over $\gamma$. The space $V$ is
finite-dimensional over $\bar k$ because $X^*$ is a free $\mathbb Z$-module
of finite rank and $R$ is finite. Instance inference supplies this.

The third and fourth families of equations in `Transport.grade`, taken at
the single operator $\tau_0$, read
$$
  Y(W\chi)=\tau_{0,d}(Y(\chi)),\qquad z_{\sigma a}=u_a\,\tau_{0,d_a}(z_a),
$$
that is, $\Psi(Y,z)=\Gamma(Y,z)$. Hence the grade lies in the finite set of the
lemma, applied with $\varphi=\gamma$. The vanishing conditions at cuts with
denominator divisible by the residue characteristic and the equations for
the other tame operators are not needed for finiteness.

## Origin

[FacetDescent](FacetDescent.md) records the source of the statement in
Waldspurger, `waldspurger-endoscopie-changement-caracteristique-preprint`,
§2.3, Lemma 2.3.2. The implemented proof is elementary linear algebra over
$\bar k$. Its route follows the description of `FiniteGradeStatement` in
[FacetDescent](FacetDescent.md): the equations of a lift of residue Frobenius
alone give a semilinear fixed-vector problem in finite dimension.
