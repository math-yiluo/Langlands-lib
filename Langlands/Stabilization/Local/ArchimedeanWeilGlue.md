# Retractions of relative Weil extensions

This is the extension argument behind the construction of $\delta$ in
Mœglin–Waldspurger, vol. II, X.9, p. 1253. The construction here extends
a homomorphism to the local Weil group itself.

For an extension $C\xrightarrow{i}W\xrightarrow{q}\Gamma$, assume $i$ is an
open embedding, $q$ is continuous and $\Gamma$ is discrete. Let $j:L\to W$
be a continuous homomorphism with $qj$ surjective. Suppose a continuous
homomorphism $r:C\to L$ lands in $\ker(qj)$, satisfies $r(a)=b$ whenever
$i(a)=j(b)$ and intertwines conjugation by $j(b)$ and $b$.

Choose a set section $s$ of $qj$ and put $l(g)=s(q(g))$. Write
$g=i(k(g))j(l(g))$. Both functions are continuous by discreteness and the
embedding property. Define $f(g)=r(k(g))l(g)$. For $g=i(a)j(b)$ one has
$i(a^{-1}k(g))=j(bl(g)^{-1})$, so $f(g)=r(a)b$. This identity gives
$f j=\mathrm{id}$ and, by moving an element of $i(C)$ past one of $j(L)$
using equivariance, multiplicativity. The kernel condition gives $qjf=q$.

`relative` applies this argument to the idèle class extension, identifying
the Krull topology on the finite Galois group with the discrete topology.
`absolute` composes the retraction with the global projection conjugated
as in the local Weil map. Cancelling the conjugating factors in the Galois
group gives compatibility with the original projection. On a local cocycle
pair, precompose the first component with this retraction and retain the
second. Projection compatibility proves both cocycle equations, and pulling
back gives the original representative, hence the original class.
