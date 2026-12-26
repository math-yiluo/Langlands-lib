# Compactness modulo norm products

This proves the topological assertions of Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.9, p. 1253.
Write $G=C_E$, $P(x)=x\sigma(x)$ and $\nu$ for the normalized absolute
value. The principal idèles form a closed subgroup, as the preimage of
the closed set of principal adèles under the map taking an idèle to its
adèle. A principal adèle in this preimage must come from a nonzero field
element. Consequently $G$ is Hausdorff.

The absolute value is invariant under $\sigma$, so $\nu(P(x))=\nu(x)^2$.
At the complex place $w$ the local exponent is two, hence $\nu(j(r))=r^2$
for positive real $r$. Define $s(r)=j(\sqrt{\sqrt r})$. The two square
roots on positive units are continuous and $\nu(P(s(r)))=r$.

Thus $f(x)=x/P(s(\nu(x)))$ lies in the compact kernel $K$ of $\nu$ and
represents $x$ in $G/P(G)$. This makes that quotient a continuous image
of $K$. Moreover $P(G)=f^{-1}(P(K))$. Indeed, if $x=P(b)$ then
$f(x)=P(b/s(\nu(x)))$, and that argument of $P$ has absolute value one
because its squared absolute value is one. The converse follows by
multiplying back by $P(s(\nu(x)))$. Since $P(K)$ is compact in the
Hausdorff group $G$, continuity of $f$ proves closedness of $P(G)$.
