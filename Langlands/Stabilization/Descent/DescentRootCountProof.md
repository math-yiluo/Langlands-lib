# Counting signed roots in a numbered component

`Langlands.Stabilization.Descent.descentRootCount` proves
[`DescentRootCountStatement`](DescentRootCount.md) for the given triple and
[simultaneous numbering](DescentNumbering.md). The bounds are a counting
consequence of the elementary types (2)–(5) in C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.6.1, p. 376
(`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
As in `DescentNumbering`, the second group in (3) has type $B_n$.
The proof uses the specified numbering throughout. It requires neither a
classification of the full root system nor an existence theorem for numberings.

## Reflection and the actual count

Write $s_r$ for the reflection in a root $r$ of the second group. Since
$j^*r=b(r)\tau(r)$ with $b(r)>0$, the two root lines match. Applying
`Langlands.Ngo.Nonstandard.reflectionComparison` to a second root $u$ gives
$$
 b(s_r u)\tau(s_r u)=j^*(s_r u)=b(u)s_{\tau(r)}\tau(u).
$$
The roots appearing on the two sides are rationally proportional. Clearing
the denominator gives integral dependence in the first character lattice by
injectivity of rationalization. Reducedness makes the roots equal up to sign,
and positivity excludes the negative sign. Cancelling a nonzero root gives
`DescentRootCount.scale_reflection`, namely $b(s_r u)=b(u)$. In a triple this
is also the multiplier on coroots.

For the numbering $e$, `Occurs T e x p` realizes the vector
$p_j=\langle u,e_j^\vee\rangle$ by a root $u$ with $b(u)=x$ and a nonzero
pairing with some simple coroot in the component. If $M$ is the first Cartan
matrix, the second is $M^t$. Hence $e_s$ gives column $M_{\bullet s}$ and
reflection in $e_s$ changes the vector to
$$
 p-p_s M_{\bullet s}.
$$
If $p_s=0$, the original nonzero pairing persists. Otherwise the pairing
at $s$ becomes $-p_s$ and witnesses membership. Reflection in $u$ itself
gives $-p$ at the same scale. The lemma `count` chooses a root for each
realized vector. Distinct vectors force distinct roots, giving an injection
into the exact subtype defining `DescentGeometry.rootCount`.

## Classical types

In rank $n\ge 2$, write $E_j$ for a coordinate vector with $0\le j<n$.
The linear map `labels c` sends $u$ to its successive differences
$u_j-u_{j+1}$ followed by $c u_{n-1}$. For $c\ne 0$ it is injective by
backwards induction. The lemmas `bc` and `cb` check the columns of $M$
against the images of $E_j-E_{j+1}$ and the final $dE_{n-1}$ with these
parameters and scales.

| Numbering | $c$ | $d$ | Chain scale | Final scale |
| --- | --- | --- | --- | --- |
| `BC n` | 1 | 2 | $a$ | $2a$ |
| `CB n` | 2 | 1 | $2a$ | $a$ |

In `classical_counts` the chain reflections swap adjacent coordinates.
They move the final root to every $dE_j$, and yield every ordered difference
since adjacent swaps generate the symmetric group. The last reflection takes
$E_j-E_{n-1}$ to $E_j+E_{n-1}$ because $cd=2$. Permuting coordinates and
negating now gives both signs of every two-axis sum.

The $2n$ signed axes are distinct since $d\ne 0$. For the chain scale,
`twoAxes` takes two copies of the ordered pairs of distinct indices. One
copy gives differences. In the other, increasing order gives a sum and
decreasing order its negative. The nonzero coordinates and their signs
recover the copy and the pair. This gives $2n(n-1)$ distinct vectors,
including when $n=2$.

## Exceptional types

For $F_4$, `fLow` starts with columns 0 and 1 and `fHigh` with columns 2
and 3. For $G_2$ the corresponding starting columns are 0 and 1, one for
each table. Each table in `f4` and `g2` comes with two arrays giving a
parent row and a simple index. A finite `decide` check verifies that each
row is either a starting column at that scale or the indicated reflection
of a strictly earlier row. The lemma `exceptional` therefore realizes each
row by well-founded induction. A second finite check verifies injectivity
of the rows with both signs. This gives 24 roots at each of $a,2a$ for
$F_4$ and six at each of $a,3a$ for $G_2$. The identity profile has no
numbering, completing the case split.
