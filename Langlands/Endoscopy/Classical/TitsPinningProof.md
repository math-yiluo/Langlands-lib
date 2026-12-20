# Reduced products of the classical pinned matrices

`Langlands.Endoscopy.ClassicalTits.pinnedMatrix` proves
[`PinnedMatrixStatement`](TitsPinning.md). For every valid signed action
in the four models, the connected part has a shortest expression. Over
any characteristic-zero field the product of pinned matrices in **every**
such expression, followed by the component matrix, equals the explicit
[monomial matrix](TitsMatrix.md).

The proof derives both the length formula and the matrix recursion from
`crossings`. All indices start at zero. Write $w=(p,f)$, where $p$ permutes
the source indices and $f_i$ indicates a flip. Multiplication on the right
changes the source columns. The auxiliary declarations are in `Pinning`.

## Measuring length by crossings

Order the signed images by the numbers `code` given by

$$
q_i=\begin{cases}
p(i)& f_i=0,\\
2n-1-p(i)& f_i=1.
\end{cases}
$$

The numbers are distinct. Put $c_x(w)=\operatorname{crossings}(w,x)$ and
let $F$ be the set of flipped indices. The statistic `len` is

$$
\ell(w)=\sum_x c_x(w)+\begin{cases}
0&\text{in D},\\
\#F&\text{otherwise}.
\end{cases}
$$

In A validity forces $F$ to be empty. The right ascent tests and their
effect on this statistic are as follows.

* For the transposition $s$ of $i,j=i+1$ the test is $q_i<q_j$.
  `pair_adj` compares the contribution from $y$ to $c_x(ws)$ with that
  from $s(y)$ to $c_{s(x)}(w)$. The swap preserves the order of every
  pair except the two orderings of $i,j$. For these, the possible sign
  pairs on an ascent are $00$ with $p(i)<p(j)$, $01$ in either order,
  and $11$ with $p(i)>p(j)$. Substitution in the crossing rule gives
  one extra contribution for $(x,y)=(i,j)$ and equality for $(j,i)$.
  Thus `crossings_adj` gives
  $$c_x(ws)=c_{s(x)}(w)+[x=i].$$
  The swap preserves the number of flips.
* Write $t$ for toggling the last sign. Only the earlier sign of a pair
  enters its crossing rule, so $c_x(wt)=c_x(w)$ for all $x$
  (`crossings_toggle`). In B and C the terminal test is that the last
  sign is unflipped, so the number of flips increases by one.
* In D the fork is $tst$ for the last adjacent transposition $s$
  (`comp_fork`). Its test is the adjacent test on $wt$. Each $t$ preserves
  $\ell$ in D, so the adjacent calculation applies between the toggles.

Consequently every ascent raises $\ell$ by one. If the test fails, the
same simple reflection is an ascent after the step (`reverse_ascent`).
Since each reflection squares to the identity, a failed test lowers
$\ell$ by one. Starting at the identity now gives `len_le`, the lower
bound $\ell(w)$ on the length of any word for $w$.

The condition `good` combines validity with even flip parity in D.
It holds for `connectedPart` and is preserved by every simple reflection,
since the fork uses two toggles. If every test is an ascent, the adjacent
tests make $q$ strictly increasing. The flipped indices then form a final
segment. In B and C the terminal test forces this segment to be empty.
In D, if the last two indices were flipped, toggling the last would give
a decreasing pair, contradicting the fork test. Parity excludes a single
flip. Thus in all four models the permutation is increasing and the
signs are trivial, giving the identity (`sorted`). The argument also
covers ranks zero and one, since the fork is invoked only when two
distinct flipped indices exist.

For any other action satisfying `good`, take a descent, construct a word
for the smaller statistic by induction, and append the reflection. This
proves `shortest`, which attains the lower bound. In particular every
shortest word has length $\ell$.

## Pinned column operations

For an arbitrary matrix $M$, denote its columns by $M_x$. Right
multiplication by $E_{ab}$ places $M_a$ in column $b$ and zeros elsewhere.
Expanding $u(X)=1+X+X^2/2$ with this rule gives the following columns of
$M u(X)u(-Y)u(X)$. Within each row the indicated indices are distinct,
and all omitted columns stay fixed.

| Lemma | $X$ | $Y$ | Indices | New columns in that order |
|---|---|---|---|---|
| `block_one` | $E_{ab}$ | $X^t$ | $a,b$ | $-M_b,M_a$ |
| `block_two` | $E_{ab}-E_{cd}$ | $X^t$ | $a,b,c,d$ | $-M_b,M_a,M_d,-M_c$ |
| `block_short` | $E_{ac}-E_{cd}$ | $2X^t$ | $a,c,d$ | $-2M_d,-M_c,-M_a/2$ |

In the short-root row $X^2=-E_{ad}$ and $Y^2=-4E_{da}$. The two quadratic
terms in the exponential polynomials therefore contribute $-E_{ad}/2$
and $-2E_{da}$. The computation uses the factor of two in the
[odd orthogonal pinning](TitsPinning.md).

Take $M=N(w)$ from `matrix` and write $\bar x$ for the reflected index.
On an adjacent ascent `crossings_adj` gives the new columns $-M_j,M_i$
at $i,j$. The same change occurs at $\bar i,\bar j$ when present, since
taking reciprocals preserves the additional minus sign. The middle
column in B stays fixed. These are the first block in A and the second
block with $(a,b,c,d)=(i,j,\bar j,\bar i)$ elsewhere.

At a terminal ascent the initial coefficient before the flip is a power
of $-1$, equal to its own reciprocal. In C the flip factor and the
symplectic sign on the reflected coefficient give $-M_{\bar i},M_i$.
In B the flip factor gives $-2M_{\bar i}$ and its reciprocal gives
$-M_i/2$. The increase in $\#F$ negates the middle column. In D toggling
the last sign just interchanges $M_j,M_{\bar j}$ (`even_left`, `even_rev`).
The fork therefore gives the second block with
$(a,b,c,d)=(i,\bar j,j,\bar i)$ by using the adjacent formula between
two such interchanges. Together these calculations give `matrix_step`,

$$N(ws)=N(w)\,\operatorname{pinned}(s)$$

for every right ascent.

## Finishing the product

If a word attains the length bound, removing its last letter leaves a
word attaining the bound and the last step was an ascent. Otherwise
`len_le` for the shorter word would contradict equality for the full
word. Induction from $N(1)=1$ gives the product in list order
(`matrix_word`).

For odd flip parity in D, `connectedPart` is $wt$. Right multiplication
by `componentMatrix` interchanges the two middle columns, undoing the
toggle and giving $N(w)$ (`matrix_component`). This includes the action
in dimension two, where the connected word is empty. In every other case
the component matrix is the identity. Applying the product formula to the
connected part gives the asserted equality with the component on the right.
