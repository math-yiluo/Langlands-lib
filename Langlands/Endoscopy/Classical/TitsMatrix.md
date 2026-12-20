# The classical Tits matrices and the returning coroots

`Langlands.Endoscopy.ClassicalTits.MatrixProductStatement` states the
multiplication law for explicit monomial matrices over any field $K$ of
characteristic zero. It uses the source torus. It is an algebraic computation
in the split basis, before descent to rational points or passage to a Levi.

## Coordinates

Write $w=(p,f)$ for `Signed n`. The permutation gives the destination of
each source axis and the bit $f_i$ records a change of sign. Thus `act`
sends $e_i$ to $(-1)^{f_i}e_{p(i)}$, and `b.comp a` applies $a$ first.
The lattice is $\mathbb Z^n$. In type A, $n$ denotes the defining dimension.
In the other types it denotes the rank. The following table gives `positive`,
with $i<j$ in all pairs.

| `Kind` | Split matrix group | Positive coroots |
|---|---|---|
| `linear` | $\mathrm{GL}_n$ | $e_i-e_j$ |
| `odd` | $\mathrm{SO}_{2n+1}$ | $e_i\pm e_j, 2e_i$ |
| `symplectic` | $\mathrm{Sp}_{2n}$ | $e_i\pm e_j, e_i$ |
| `even` | $\mathrm O_{2n}$ | $e_i\pm e_j$ |

`valid` excludes flips in type A. The full type D action includes the swap
of the two middle axes, which fixes the positive system and realizes the
chosen diagram involution. The torus of the defining representation has
exponents $x_i$ on the initial axes, $-x_i$ on the paired axes in reverse
order, and zero at the odd middle. Type A has only the initial axes.
`torus k K x t` evaluates this cocharacter at $t\in K^\times$.

## Column formula

Number positions from zero. Each initial column $i$ goes to $p(i)$, reflected
in the antidiagonal if $f_i$ is set. For each $i<j$, add one to the count
`crossings` at $i$ if $f_i$ is set or $p(j)<p(i)$. Add one at $j$ if $f_i$
is set and $p(i)<p(j)$. These rules count moves toward the larger absolute
index. An unflipped earlier axis can cross a later axis once. An earlier
axis going to the dual side must pass that later axis on the way to the
last position, and can pass back on the other side. The adjacent pinned
matrix acts by a minus sign on the axis moving to the larger index, including
on the dual side. For type A this is the inversion count of
`NormalizedIntertwining.titsExponent` in `Representation.NormalizedIntertwining.Basic`.

Take $(-1)$ to this count. For a flipped axis include the additional factor
$-2$ in type B, $-1$ in C and $1$ in D. They come from the three-dimensional
short-root matrix, the two-dimensional symplectic matrix and the middle
swap, respectively. For a paired column use the reciprocal coefficient,
negated for a flip in the symplectic case to preserve the alternating form.
The middle coefficient in type B is $(-1)^{\#\{i:f_i\}}$. All remaining
entries are zero. This explains the origin of `matrix`. Equality with
products along reduced expressions is a separate mathematical assertion.

## Product

For valid $a,b$, let $S$ be the `returning` subset of the displayed positive
coroots. A coroot $r$ belongs to it precisely when $-ar$ and $bar$ are
positive. Coroots have the same sign as the corresponding roots. Put
$x=\sum_{r\in S}r$ (`defect`). The statement is

$$N(b)N(a)=N(ba)\,x(-1).$$

Langlands–Shelstad put the factor on the left. Moving it to the right acts
on their coroots by $(ba)^{-1}$. Their positive $s$ satisfies
$b^{-1}s<0$ and $a^{-1}b^{-1}s>0$, giving exactly $r=(ba)^{-1}s$ above.
This is the convention on p. 153 of AGIKMS. In the convention of
`GenericIntertwining.LiftProduct`, the element on this side is $z^{-1}$.
The statement concerns the matrix identity alone.

## Sources

* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
  and co-tempered A-packets of classical groups*, `agikms-2410-13504-v3-pdf`,
  SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
  §1.7 pp. 23–24, A.3 pp. 140–142 and A.6 p. 153.
* Langlands and Shelstad, *On the definition of transfer factors*,
  `langlands-shelstad-1987-definition-transfer-factors`, SHA-256
  `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`,
  §2.1 and Lemma 2.1.A, pp. 8–9 of the retained PDF.
