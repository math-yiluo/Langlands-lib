# Torus coordinates under an isomorphism of endoscopic groups

The lemmas in `Weil.PointTransport` derive the change of coordinates for
[admissible embeddings](EndoscopicGroup.md) from the conditions in
[`IsPointTransport`](WeilPointTransport.md). They implement the passage
from the group isomorphism of Langlands–Shelstad (1987), §1.2, to the
torus maps of §1.3, pp. 6–7.

Let $\alpha:H\to J$ be the given $F$-isomorphism. For $i:S\to J$ put
$i'=\alpha^{-1}\circ i$. If $i(t)=\alpha(h)$, then $i'(t)=h$ by
`pull_point`. Also `pull_roots` identifies the two root sets as sets of
characters of $S_K$. After base change, apply
[`roots_subset_comp`](../../GroupScheme/Lie/Functoriality.md) once to
$\alpha^{-1}$ and once to $\alpha$ to get both inclusions.

Write $S_H,S_J$ for the tori of the splittings, with inclusions $i_H,i_J$.
Take $\rho:S_H\to S_J$ and $k\in H(K)$ from `IsPointTransport`. Suppose
$b:S_J\to S_K$ is the isomorphism given by conjugation by $y\in J(K)$.
For $t\in S_H(K)$,
$$
 i'_K(b(\rho(t)))
 = \alpha^{-1}\big(y i_J(\rho(t))y^{-1}\big)
 = (\alpha^{-1}(y)k)i_H(t)(\alpha^{-1}(y)k)^{-1}.
$$
Thus the new isomorphism is $b\circ\rho$. Conversely, a conjugator
$z\in H(K)$ gives $y=\alpha(zk^{-1})$, and precomposing with $\rho^{-1}$
recovers the equation on $S_J(K)$.

For $f:S\to T$, fix the isomorphism $e$ from the splitting torus of $G$
to $T_K$. The equation $f_* b_*=e_* m$ becomes
$f_* (b\circ\rho)_*=e_*\ell$ because $m\rho_*=\ell$. Composing with
$\rho_*^{-1}$ reverses this step. `coordinates` proves the equivalence
with $e$ fixed, which also lets `admissible` keep the conjugator in $G$.
Finally, `dual` applies the formula for $j_J$ to a character $u$ of
$X_*(T_K)$ pulled back along $f_* b_*$. Associativity gives
$$
 j_J(u\circ f_*\circ b_*) =
 x j_H(u\circ f_*\circ (b\circ\rho)_*)x^{-1}.
$$
The dual embedding on the abstract torus therefore stays the same.
