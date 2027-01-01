# Simultaneous conjugacy for pinned families

`Langlands.Group.MatrixTorusExtension.PinnedExtensionStatement` strengthens
[`ExtensionStatement`](MatrixTorusExtensionStatement.md). It uses the same
charts $(H,j)$ and $(H_1,j_1)$, the same surjection $f:Y_1\to Y$ identifying
the sets of curve roots bijectively, and the same condition that each element
of $H_1$ normalizing $j_1$'s torus has a compatible element of $H$.

## Pinned families

`Pinned H s` means that each matrix $s_\sigma$ normalizes $H$ and that
all of them preserve one pinning. Its chart $(H,k)$ can use any finite free
lattice $X$, independently of $j$ and $Y$. A set $\Delta\subset X$ of
curve roots is linearly independent over $\mathbb Z$. For every curve root
$x$, one of $x,-x$ is a finite sum of members of $\Delta$ with natural
coefficients. Each $x\in\Delta$ has an injective additive group map $u_x$
from the complex line into $H$, polynomial in each matrix entry and satisfying
$$
k(z)u_x(r)k(z)^{-1}=u_x(z(x)r).
$$
For each $\sigma$ some additive automorphism $d$ of $X$ permutes $\Delta$
and satisfies
$$
s_\sigma k(z)s_\sigma^{-1}=k(z\circ d^{-1}),\qquad
s_\sigma u_x(r)s_\sigma^{-1}=u_{d x}(r)\quad(x\in\Delta).
$$
This internal predicate extracts the torus and root-map conditions of
`Langlands.Endoscopy.Global.IsSplittingSection` in `KernelCharacter`.
The index type is arbitrary. No group law, topology or Galois action on it
is required.

## Extension and simultaneous conjugacy

One homomorphism $i:H\to\mathrm{GL}_{n_1}(\mathbb C)$ satisfies all the
conclusions of `ExtensionStatement`. It is a closed embedding into $H_1$
with $i(j(z))=j_1(z\circ f)$ and $H_1=Z(H_1)i(H)$. For any compatible
pair of matrices normalizing their respective groups and tori it
intertwines their conjugations up to a single inner twist from $H$ for
that pair.

In addition, let $s,t$ be pinned families for $H,H_1$ with the same index
type, with their pinnings chosen independently. Suppose for every $\sigma$
there exists $v_\sigma\in H$ such that
$$
t_\sigma i(x)t_\sigma^{-1}=i(v_\sigma y v_\sigma^{-1})
\qquad (x\in H,\ y=s_\sigma x s_\sigma^{-1}).
$$
There exists **one** $u\in H_1$ for which $u t_\sigma u^{-1}$ conjugates
$i(x)$ to $i(y)$ for all $\sigma,x$. The motivation for this additional
clause is the rigidity of a pinning under inner automorphisms. Aligning
the two pinnings once should remove all the individual twists, as needed
when comparing splitting sections along central inclusions.
