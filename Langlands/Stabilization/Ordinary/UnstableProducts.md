# Products with an unstable factor

In Arthur, *A stable trace formula III. Proof of the main theorems*,
§3, p. 39 after (3.10), the unstable part of the span of restricted
products is spanned by products unstable at some place. The proof of
Corollary 5.2(b), §5, pp. 72–73, uses the analogous assertion for
products satisfying the two-place condition (iii), with instability as
condition (iv). This module proves the underlying linear algebra in the
namespace `Langlands.Stabilization.Ordinary.TestRestrictions`.

Let $p$ be a multilinear product over a finite set of places $V$. Given
local stable images $\sigma_v:H_v\to S_v$, assume a linear map $q$ on
the global test space with
$$
 q(p(f))=\bigotimes_{v\in V}\sigma_v(f_v).
$$
The unstable subspace here is $\ker q$. Identifying the global stable
image with such a map, or proving equality of their kernels, is an input
in applications. `HasUnstable σ f` means that some $\sigma_v(f_v)$ is
zero. Neither surjectivity of the maps nor injectivity of the product on
the tensor product is required.

`products_inf_ker` treats any predicate $P$ on families of factors such
that if $P(f)$ holds, it continues to hold on $g$ whenever $g_v\in C_v$
at every place with $f_v\in C_v$, for prescribed local subspaces $C_v$.
It identifies the intersection of `products p P` with $\ker q$ as the
span obtained by imposing `HasUnstable σ` on the generators.
`globalZero_inf_ker` specializes this to membership in local subspaces
at a specified set of places. `twoPlace_inf_ker` specializes it to
membership in the cuspidal subspaces at two distinct places.

## Proof

In one place choose a section of $\sigma$ on its range and extend it
linearly to $s:S\to H$. Do the same for the restriction to $C$ to get
$u:S\to C\subseteq H$. Then
$$
 r=u+s\circ(1-\sigma\circ u)
$$
satisfies $\sigma r\sigma=\sigma$, and $r\sigma$ preserves $C$ since
the second summand vanishes on $\sigma(C)$. This is `split_preserving`.

`sub_mem_unstable` replaces the factors of $f$ by those of $g$ on a
finite subset, one index at a time. With $g_v=r_v(\sigma_v(f_v))$, each
successive difference is a product with one factor $f_v-g_v\in\ker\sigma_v$.
All factors still satisfy the required memberships since each $C_v$ is
closed under subtraction. Thus $p(f)-p(g)$ belongs to the desired span.
By the universal property of the tensor product, the multilinear map
$p\circ(r_v)_v$ induces a linear map $L$ with $p(g)=Lq(p(f))$. The inverse
image of the desired span under $1-Lq$ therefore contains every generator
and hence the original span. On $\ker q$ this map is the identity. The
reverse inclusion follows since one zero factor makes the tensor zero.
