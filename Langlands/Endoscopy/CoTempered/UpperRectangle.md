# The upper rectangle on the line of standard exponents

`MainDiagram.UpperRectangleStatement` isolates Steps 1 and 2 of AGIKMS,
*Local intertwining relations and co-tempered A-packets of classical groups*,
Theorem 6.5.1 (pp. 114–115). It uses the Weyl elements of §6.4 and a
multiplication hypothesis modeled on Proposition 1.7.2.

## The two paths

A `Rectangle` uses six induced representations. Here the prime means Weyl
translation. Before identification of translates or passage to the image,
the arrows and labels are as follows.

| Arrow | Source | Target | Weyl element |
|---|---|---|---|
| `reorder` | $P_2$ | $P_1$ | $w_2$ |
| `long` | $P_1$ | $P_0$ | $w_1$ |
| `bottom` | $P_0$ | $P'_0$ | $u$ |
| `sorted` | $P_2$ | $P'_2$ | $w_2^{-1}u w_2$ |
| `reorder'` | $P'_2$ | $P'_1$ | $w_2$ |
| `long'` | $P'_1$ | $P'_0$ | $w_1$ |

The first three rows form `leftPath` and the last three `rightPath`.
For purely imaginary twists `TemperedValues` requires the six operators to
belong to a single partial system `Multiplicative`. At fixed source, target
and Weyl element its graph has at most one value. Consecutive arrows give a
value for the product, with the second label on the left. The assumption
that $u$ commutes with $w_1$ gives the word identity

$$
 u w_1 w_2 = w_1 w_2 (w_2^{-1}u w_2).
$$

## The parameter and the continuation hypothesis

Write $b=2\beta+1$ and let $e_1,\ldots,e_k$ be real. `exponents` gives
$p=(s+\beta,s+\beta-1,\ldots,s-\beta,e_1,\ldots,e_k)$. The residual list
may be empty. For each $s$ in a punctured neighborhood of zero, use the
auxiliary complex line

$$
 z\longmapsto i\operatorname{Im}p + z\operatorname{Re}p.
$$

It has purely imaginary coordinates for imaginary $z$, and passes through
$p$ at $z=1$. This replaces multivariable uniqueness by uniqueness along
one complex line at a time. `Rectangle.Continues` requires linear charts
on the source and target along the line. In these charts, every algebraic
dual coefficient of each path is meromorphic on the complex plane and
continuous at $1$. The two paths use the same charts. There is no condition
that the charts at $1$ are identities, since they are invertible.

At $p$ the six maps are required to be those of `Fiber.rectangle`, so each
long arrow factors as the quotient followed by the inclusion of its image.
The conclusion is `Fiber.Upper` for all sufficiently small nonzero $s$.
The statement does not assert the classical multiplication and regularity
inputs or require a value of the bottom map at $s=0$ to be regular.
