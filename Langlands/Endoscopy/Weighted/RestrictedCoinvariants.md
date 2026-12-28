# Coinvariants of the restricted centralizer

Let $J$ be the restricted centralizer of `OrbitFamily`, with integral
subgroups $U_i$ given by the inverse images of the ambient model subgroups.
`LocalAction` supposes that $F$ acts by $F_i$ on coordinates and that,
for almost all $i$, every $z\in U_i$ admits $b\in U_i$ with $zF_i(b)=b$.
Put $\partial_i b=b/F_i(b)$ and $\partial t=t/F(t)$. Then `equiv` identifies
$$
  J/\partial J \simeq \bigoplus_i J_i/\partial_i J_i.
$$
The local classes of an adele have finite support by integral Lang
solvability. Any finite family of classes can be lifted, choosing $1$ at
every zero component. If the local classes of an adele vanish everywhere,
choose local preimages under $\partial_i$, choosing integral ones whenever
the coordinate is integral and the integral Lang property holds. The
preimages then form an adele. This proves the kernel identity used in the
first isomorphism theorem.

Suppose given additive maps $f_i$ from these local quotients to a common
abelian group. Write $T$ for the sum of the images of the components.
`obstruction` assumes that the image of the principal subgroup $R$ in the
direct sum equals the kernel of the summation map defined by the $f_i$.
Pulling this equality back gives
$$
 a/j\in R\,\partial J \quad\Longleftrightarrow\quad T(a)=T(j).
$$
The exactness assumption on principal elements is a separate global input.

`inverse_frob` computes the classes of $F(j)^{-1}$ as the negatives of
those of $j$, because $j/F(j)$ is a boundary. For the glued parameter $a_c$
of a tuple of orbit labels with class zero outside $D$,
`match_inverse_frob` consequently tests matching with $F(j)^{-1}$ by
$\sum_{i\in D} f_i([a_{ic_i}])=-T(j)$. Here the coordinates are the local
twists of `RestrictedOrbits`. This sign computation works for arbitrary
$f_i$ satisfying the exactness assumption.
