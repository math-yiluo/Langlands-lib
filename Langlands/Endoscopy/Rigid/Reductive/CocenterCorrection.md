# Correcting the defect of a central lift

For a group $\Gamma$ acting on a group $A$, `defectCorrection b c` is the
cochain
$$
a(\sigma,\tau)=c(\sigma,\tau)
  \bigl(b_\sigma\,\sigma(b_\tau)\,b_{\sigma\tau}^{-1}\bigr)^{-1}.
$$
It arises by solving for the missing factor in a prescribed defect equation.
If $b$ is central, $c$ is a two-cocycle and $a$ is central, direct expansion
of the coboundary of $b$ and cancellation give the two-cocycle identity for
$a$. When $c$ is central as well, a cochain $n$ of defect $a$ gives a
cochain $n b$ of defect $c$.

`exists_cochain_of_central_lift` applies this calculation over a field with
`IsLocalInvariant`. Let $G$ be connected reductive with simply connected
derived subgroup $j:D\to G$, and $f$ the fppf quotient by $D$. Suppose the
locally constant central cochain $b$ and locally constant central two-cocycle
$c$ in $G(K)$ have $f(\delta b)=f(c)$. Then there is a locally constant
$G(K)$-cochain $\zeta$ with $f(\zeta)=f(b)$ and $\delta\zeta=c$.

Indeed, $a$ takes values in the kernel of $f$. The kernel identity gives
unique lifts to $D(K)$ and injectivity of $j$ gives local constancy and the
cocycle identity there. The description of the center of $D$ as the inverse
image of the center of $G$ shows that the lifted cocycle is central.
`exists_sc_defect` supplies a cochain $n$ in $D(K)$ realizing it. The
cochain $j(n)b$ therefore has the required defect and projection.
