# Central character selection on cuspidal tests

Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3,
pp. 56–57, drops the properly induced terms on a cuspidal function
and keeps the elliptic terms with unitary central character in the
finite expansion. This reduces rapid decay to the tempered case.
The following argument is a sufficient criterion for this reduction
on a subspace $X$ of compact tests. In the intended application $X$
is killed by the proper constant terms.

## Restricting the expansion

For a family of linear operators $\rho_z$ preserving $X$, write
$E_\mu$ for the forms satisfying $T\circ\rho_z=\mu(z)T$ for every
$z$. Suppose each generator in $S$ is such a form for some $\mu$.
Then `select_central_mod` proves
$$
 U\in E_\omega,\quad U\in\operatorname{span}(S)+X^\perp
 \quad\Longrightarrow\quad
 U\in\operatorname{span}(S\cap E_\omega)+X^\perp.
$$
Indeed `mem_span_mod_iff` says that the hypothesis modulo $X^\perp$
is exactly a span condition on the restricted forms. The restrictions
are eigenforms for the operators on $X$. Apply `span_inf_centralSpace`
there. A generator restricting to zero contributes nothing. For
every other selected generator, uniqueness of the eigenvalue for
each restricted operator gives $\mu=\omega$ on the original space.
This needs no central character for the discarded error.

## Trace estimate

`twistedForms` consists of the forms on compact tests obtained from
the given family `temp` on the compact orbital quotient by requiring
unitary central character and twisting the test by $\exp(\ell(H(g)))$,
with $\ell$ real additive. In `matching_mod` we first select the full
unitary central character of $U$, then its given character $\zeta$ on
the subgroup $Z$. Translation by $z$ acts on tests by
$f(g)\mapsto f(z^{-1}g)$. If some positive multiple of every group
height is the height of a central element, `realHeightTwist_eq_of_unitary`
removes the real twist. The remaining forms belong to `matchingForms`,
with translation multiplier $\zeta(z)$ on all compact tests.

In `rapid_of_expansion_mod`, $U$ is the distribution character of an
admissible irreducible unitarizable representation with $Z$ acting by
$\zeta$. Assume the expansion by `twistedForms` modulo $X^\perp$.
For an almost compact central test $\varphi$ and heights $s(a)$,
assume each slice $\varphi_{s(a)}$ lies in $X$. Evaluation on these
slices gives a linear map from distributions to sequences. It kills
$X^\perp$, so the trace sequence belongs to `rapidSequences` if the
sequences for the matching forms do. The conclusion bounds the
sequence after multiplication by every nonnegative integral power
of $1+\|a\|$. The expansion and the estimates on the matching forms
are hypotheses. No parametrization of the elliptic characters is
asserted here.
