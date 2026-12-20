# Left translation from the scalar data of the parameter

`LeftCocycleFromFactorsStatement` gives a conditional form of Lemma A.6.1
in AGIKMS, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, Appendix A.6, pp. 151–156
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
It uses the normalized smooth induction model for a locally compact
nonarchimedean group. It applies to any complex inducing representation
$\pi$ satisfying the stated central action, including twists if they
satisfy that action with the corresponding parameter.

Take lifts $a,b,w$ between three Levi subgroups and a `LiftProduct` $p$.
Writing $z$ for `p.z`, the convention is $\tilde w=\tilde b\tilde a z$
with $z$ central in the full source Levi. Thus the correction in the
paper's convention is $z^{-1}$. Let $Q,Q',Q''$ be any parabolics with
these prescribed Levi subgroups, transported together with their radicals
by the three lifts. They can differ from the parabolics used to present
the lifts. Let `A` and `C` be the root factors and determinant comparison
of `LiftScalar`, and assume `Compatible A C`. Supply a function $e$ from
the cocharacter group $X$ to the first Levi, modeling evaluation at $-1$,
with $z^{-1}=e(x)$ and $e(x)^2=1$ for the specified $x$ of `C`. Assume
$\pi(e(y))v=\chi(y)v$ for all $y\in X$ and all $v$, where $\chi$ is the
character of `C`.

Write $\ell_a$ for left translation with scalar `A.first`, and similarly
$\ell_b,\ell_w$ with `A.second` and `A.direct`. The conclusion in
`LiftProduct.LeftCocycle` is equality of intertwiners
\[
 \ell_w(\pi)= I_{Q''}(p.\mathrm{cast})\circ\ell_b(a\pi)\circ\ell_a(\pi).
\]
The cast identifies the successively transported representation with
$w\pi$ by the identity on its carrier. Identifying $e$ geometrically,
matching the central character, and realizing the scalar data for the
group are separate inputs. This statement concerns the translation part
of the normalized operator.
