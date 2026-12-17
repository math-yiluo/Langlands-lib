# The Weyl integral in a larger Levi

This module treats the convergent integral defining $J_P(w,\pi_\lambda)$ in
AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
groups*, arXiv:2410.13504v3, §1.7. It gives the change of variables needed
when inducing a maximal step as in §2.3.

For source and target radicals $N,N'$ and a lift $w$, `HasWeylIntegral`
requires a function on $(wNw^{-1}\cap N')\backslash N'$ whose value on the
class of $y$ is $f(w^{-1}yx)$. It requires absolute convergence on all
smooth dual tests for the inducing representation and a common representing
vector. The descent condition determines the function on the entire left
quotient. No normality of the intersection is needed.

Let the common outer parabolic have Levi $L$, radical $U$ and half modulus
$c$. Take $w\in L$. The group $U$ lies in both $wNw^{-1}$ and $N'$ since
$L$ normalizes $U$. Thus `Refinement.weylQuotientEquiv` is the quotient
homeomorphism from projection to $L$, with inverse induced by inclusion.
The inner measure is the pushforward of the given ambient measure.
`weylMeasure_rightInvariant` shows that this prescription preserves right
invariance. It does not identify an independently normalized measure with
this pushforward.

`weylIntegrand` descends the section by source radical invariance, using
unimodularity to remove its half-character. Suppose $N'$ is a limit of
compact subgroups. Then $c(y)=1$ for $y\in L\cap N'$, so the slice at $x$
satisfies

$$
 f_x(w^{-1}y)=c(w^{-1}y)^{-1} f(w^{-1}yx)=c(w)f(w^{-1}yx).
$$

`hasWeylIntegral_slice_iff` transports the tests by the Levi equivalence
and changes variables using the homeomorphism. Both directions include
integrability. Consequently `hasWeylIntegral_induce_iff` identifies the
inner integral at the identity on all sections with the ambient formula
at every point for $c(w)^{-1}\operatorname{induce}(J)$. The reverse
implication uses surjectivity of the slice at the identity. The target
carrier uses a continuous group isomorphism from the target Levi to the
source Levi, taken to be conjugation by $w^{-1}$ in the Weyl application.

For $w$ in a compact subgroup of $L$, $c(w)=1$. If the source Levi is
closed, uniqueness of the smooth weak integral then identifies any ambient
operator satisfying the formula with `induce J` whenever the inner formula
holds (`eq_induce_of_hasWeylIntegral`). These are comparisons on the
domain of convergence. Meromorphic continuation is a separate question.
