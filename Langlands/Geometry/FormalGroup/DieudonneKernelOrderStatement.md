# Kernel order at a sufficiently high level

`FiniteDieudonneRealization.KernelOrderStatement` concerns a morphism
$f:G\to H$ of $p$-divisible groups over a perfect field $k$ of
characteristic $p$ and a finite contravariant Dieudonné realization $D$.
Write $M$ for the inverse limit of the finite modules and $W=W(k)$.
If $p^n M(G)\subseteq f^*M(H)$, the rank of the scheme kernel of
$f_n:G_n\to H_n$ at any base point is

$$p^{\operatorname{length}_W(M(G)/f^*M(H))}.$$

The exponent uses `ENat.toNat`. Its finiteness follows from the level
bound and finite length of the level modules. The assertion is derived
from `FiniteDieudonneRealization.order_eq` and the identification by
`DieudonneSystem.ev` of the level module with reduction modulo $p^n$.
The kernel is taken before passing to points, so the order includes the
infinitesimal part.
