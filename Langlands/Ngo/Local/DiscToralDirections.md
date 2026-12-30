# Integral directions of toral lines

`Langlands.Ngo.Local.DiscToralDirectionsStatement` is an auxiliary result
for the specialization argument in the setting of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.7, pp. 46–47.

Let $G$ be split pinned over $k$, with a characteristic map obtained from
Chevalley restriction. Let $K$ extend $k$, $O=K[[t]]$, and $E$ be the
separable closure of $K((t))$ with its compatible scalar maps. For the
character lattice $X$ of the pinned torus there is a single $K$-linear map
$\operatorname{Hom}_{\mathbb Z}(X,K)\to\operatorname{Lie}(G)(K)$ taking the
character differentials of each toral tangent vector to its image in the
ambient Lie algebra.

Suppose that conjugation by the same element of $G(E)$ takes two toral
vectors $\xi,z$ to the extensions of $Y,V\in\operatorname{Lie}(G)(O)$.
Write $x$ for the toral coordinate point of $\xi$ over $K$. Let $D$ be any
$k$-algebra embedded in $E$ by $e$ whose image contains every element
integral over $O$. Then $z$ lifts to a toral tangent vector over $D$.
Writing $d:X\to D$ for its additive character coordinates, there are toral
points with coordinates $x(m)+a e(d(m))$ for $a\in K$, where $x(m)$ denotes
evaluation on the linear function associated to $m\in X$. Every Weyl
invariant function over $K$ takes values on this line fixed by the full
Galois group of $E/K((t))$.

The integral lift comes from integrality of toral functions over the values
of polynomial functions on the conjugate. The Galois assertion follows by
restricting invariant functions along the conjugate line $Y+aV$ and extending
scalars from $k$ to $K$. In the application $K$ is algebraically closed
and $D$ is the integral closure of $O$ in $E$.
