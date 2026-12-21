# The principal torus and the trace Whittaker phase

`SignedDirectionsStatement` gives the triangular and character identities
for the ambient general linear group in `ExponentialFiltrationStatement`.
It combines the signed twist calculation in `Endoscopy.PinnedTwist` with
`Tempered.ExponentialSupportStatement` and the diagonal weight calculation
used in `SplitBC.SplitDirectionsStatement`.

Let $E/F$ be a finite extension of characteristic zero with the module
topology, with $F$ a field with
continuous ring operations. Assume $E$ is complete and nontrivially
ultrametrically normed, with nonarchimedean additive group. For $n\ge 0$
let $G=\mathrm{GL}_{n+1}(E)$, $U$ its upper unitriangular subgroup and
$Q$ its lower triangular subgroup. Use the standard character $\chi$ of
$U$ for the trace pullback of a unitary additive character $\psi$ of $F$.
Let $\theta$ be the signed inverse transpose twist with coefficient
automorphism $\sigma\in\operatorname{Aut}_F(E)$ satisfying $\sigma^2=1$.

Both subgroups are closed and stable under $\theta$. The character is
locally constant and $\theta$-invariant. There exists a homomorphism
$a:F^\times\to G$ fixed by $\theta$ whose conjugation on matrices
multiplies the $(i,j)$ entry by $t^{2i-2j}$ at $t\in F^\times$.

For every $X$ sufficiently close to zero, every $g$ with matrix $\exp X$
and every $t\in F^\times$, put $z=a(t)g a(t)^{-1}$. Then $z\in U$ exactly
when $X$ is strictly upper triangular, and $z\in Q$ exactly when $X$ is
lower triangular. In the first case the character is
$$
 \chi(z)=\psi\left(t^{-2}\operatorname{Tr}_{E/F}
                 \sum_{i=0}^{n-1}X_{i,i+1}\right)
$$
with values viewed as complex units. The neighborhood of zero is common
to all $t$.
