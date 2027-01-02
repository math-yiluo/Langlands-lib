# Membership at the lower endpoint

Let $F$ have characteristic two, a root of $X^2+X+1$, and uniformizer $t$.
Put $K=F^{\rm nr}$ and let $a$ be the image of $t$. Assume `IsQuartic K D a v`
for a finite Galois field extension $D/K$. `LowerEndpointStatement` says
that a rational point of the norm-one torus with coordinate $1+av$ lies in
`inducedTorusStandardImages` at depth $1/4$.

Here is the calculation motivating this endpoint in the wild norm-one
example of `notes/errata/kaletha-prasad-2023-bruhat-tits-new-approach.md`.
Choose independent translations $\sigma,\tau$ of $v$ by constants in
$\mathbf F_4$. Write $d_\gamma(b)=b/\gamma(b)$, $y=d_\sigma(v)$ and
$z=d_\tau(v)$. The translations have order two, so
$$
d_\sigma(y)d_\tau(z)d_\sigma(z)^{-1}
= y^2 z\sigma(z)=v^4/N_{D/K}(v)=1+av.
$$
Both $y$ and $z$ have standard depth $1/4$ in the induced torus
$\operatorname{Res}_{D/K}\mathbf G_m$. Indeed $v$ and its translates have
order $-1/4$ with the order on $K$ extended to $D$, and the differences of
distinct translates are units. The maps $d_\gamma$ take values in the
norm kernel, giving precisely the kind of images used in the statement.

The definitions of standard depth and the induced generators are those of
Kaletha–Prasad, *Bruhat–Tits Theory* (2023), Definitions B.5.1 and B.10.8(2),
with the correction of 1 November 2024, p. 50. The exclusion at greater
depths is a separate assertion.
