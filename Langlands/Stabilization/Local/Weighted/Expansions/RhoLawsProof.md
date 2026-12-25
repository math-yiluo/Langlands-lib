# Computing and projecting the orbital coefficients

`rhoLaws` proves `RhoLawsStatement` in its full universe generality
(parameters `u v w z s w'`). It is the conjunction of `rhoEvaluation`,
`rhoClassProjection` and `rhoEmpty`.

**Source.** C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), source ID
`moeglin-waldspurger-2016-twisted-stabilization-1`, in two places. One is
the lemma at the end of II.3.1 (printed p. 279), which gives
$\operatorname{Ann}^{\tilde G_J}_{\tilde M}\subseteq\operatorname{Ann}^{\tilde G}_{\tilde M}$
by an inclusion of restriction images. The other is II.3.2 (printed
pp. 279–282): property (i) of the Proposition on p. 280, the inverse
expression (3) on p. 281, the definition (5) and the normalization (6) on
p. 282.

**Normalization.** It is the one of `Rho`. Haar measures are fixed, which
identifies the lines $\mathrm{Mes}(M(F))^*$ with $\mathbb C$. $B$ is an
orbital basis of the geometric distributions $D$ at the semisimple class.
The logarithmic product of a base $C$ is
$u_C(a)=\prod_{\alpha\in C}\log|\alpha(a)-\alpha(a)^{-1}|_F$, with the
residue-normalized absolute value $|\varpi|_F=q^{-1}$. It is taken as a
germ at $1$ modulo Haar-null sets. The class sum `classSum F S n J (b i)`
is $\sum_{C\in\texttt{basesIn}(S,n,J)} b_i(C)\,u_C$. The weights $b_i$
are arbitrary real functions on bases: for (5) they are `basisWeight`,
that is $m(C,\gamma)\operatorname{sgn}(C,\gamma)$. `inverseRhoJ` and
`inverseClassSum` carry the extra sign $(-1)^n$ of (3), with $n$ the
relative rank. In rank zero $U_\emptyset\simeq\mathbb C$ through the germ
of the constant function $1$. The proof uses none of these choices beyond
the definitions. It holds for every finite set $S$ of integral characters,
every $n$, every lattice $J$ and all weights.

## Evaluation (`rhoEvaluation`)

`classGerm_mem` lifts `classSum_mem`, by which the class sum lies in
`representatives F S n J`, to its germ. Since `U F S n J` is the image of
`representatives` under `germ`, the germ lies in $U_J$. This provides the
membership witness `hb` required by the statement.

On $B_i$, `Module.Basis.constr_basis` evaluates `rhoJ` to the pure tensor
$[\text{class sum}]\otimes\overline{B_i}$ in
$U_J\otimes(D/\operatorname{Ann})$, as in (5). `testCoefficient`
contracts the second factor against a test $f$. For the pure tensor this
gives $B_i(r(f))$ times the germ, by definition (`rfl`). For `inverseRhoJ`
the same contraction gives $(-1)^n B_i(r(f))$ times the germ. Rewriting
`inverseClassSum` as $(-1)^n$ times the class sum and commuting the two
scalars (`smul_comm`) puts this in the stated form, with the germ of
`inverseClassSum`.

## Projection (`rhoClassProjection`)

The statement takes as hypotheses the inclusion
$\operatorname{im} r\subseteq\operatorname{im} r'$ of restriction images
and the equality $b'_i(C)=b_i(C)$ on every base of
$\texttt{basesIn}(S,n,J)$. Here $r'$ belongs to the smaller system, with
restricted roots $S\cap J$ (`rootsIn S J`). For a particular pair
$\tilde G_J\subseteq\tilde G$, p. 279 derives the first hypothesis from the
inclusion of Weyl groups. The second is what p. 282 takes from (5) and
1.5(4) when it calls (i) immediate. Both are inputs here.

* `orbitalAnn_le`: let $\delta$ kill every $r'(g)$. For a test $f$, the
  hypothesis gives some $g$ with $r'(g)=r(f)$, so
  $\delta(r(f))=\delta(r'(g))=0$. Hence
  $\operatorname{Ann}(r')\subseteq\operatorname{Ann}(r)$, which is the
  lemma of p. 279 in this form. The quotient map
  $D/\operatorname{Ann}(r')\to D/\operatorname{Ann}(r)$ is therefore
  defined.
* `representatives_rootsIn` with $K=J$ gives equality of the spans of
  functions for $S\cap J$ and $S$, and hence
  $U_J(S\cap J)=U_J(S)$. This is the remark on p. 279 that $U_{J'}$ does
  not depend on the ambient space.
* `basesIn_restrict` with $K=J$ shows that the two class sums run over the
  same finite set of bases. Their weights agree there by hypothesis, so
  `Finset.sum_congr` shows that the two class sums are equal.
* The map $\pi$ of the statement tensors the identification of the two
  $U_J$ with the quotient map. By `TensorProduct.map_tmul` it sends the
  value of the $r'$-coefficient on $B_i$ to the value of the
  $r$-coefficient on $B_i$. Two linear maps that agree on the basis are
  equal (`Module.Basis.ext`), which gives
  $\pi\circ\rho^{\tilde G_J}_J=\rho^{\tilde G}_J$. This is property (i)
  of the Proposition on p. 280. Since $\pi$ is linear and `inverseRhoJ` is
  $(-1)^n$ times `rhoJ`, the same holds for `inverseRhoJ`.

## The empty class (`rhoEmpty`)

The restriction is the identity of $A.Q$. A distribution that kills every
test is zero as a linear functional, so `orbitalAnn` is $\bot$. By
`U_zero`, $U_\emptyset$ is spanned by the germ of the constant $1$, which
therefore lies in it. By `basesIn_zero`, $\varnothing$ is the only base
of rank zero. The class sum then reduces to $b_i(\varnothing)=1$ times
the empty product, which is the constant function $1$. So the coefficient
agrees with $\gamma\mapsto 1\otimes\overline{\gamma}$ on the basis, hence
everywhere. This is (6) on p. 282: for $\tilde M=\tilde G$, $\rho_\emptyset$
is the identity modulo $U_\emptyset\simeq\mathbb C$.
