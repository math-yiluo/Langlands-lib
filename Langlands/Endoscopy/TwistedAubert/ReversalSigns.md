# The sign of reversal on a stable set of cuts

`Langlands.Endoscopy.TwistedAubert.reversalSigns` proves `ReversalSignsStatement`
from [GLChain](GLChain.md). Each orbit of cuts contributes one factor of
$-1$ to the alternating weight, whether reversal fixes one cut or exchanges two.

## Pairing inversions

Let $a$ be any involutive permutation of a linearly ordered type, and let $s$
be a finite set with $a(s)=s$. By the [orientation convention](../../Representation/Aubert/Twisted/Orientation.md),
`orientationSign` is the product of $-1$ over the inversions
\[
  I=\{(i,j)\in s\times s\mid i<j,\ a(j)<a(i)\}.
\]
The map $\tau(i,j)=(a(j),a(i))$ acts on $I$. Stability puts both entries
in $s$, and $a^2=1$ interchanges the two defining inequalities. Applying
$\tau$ twice recovers the original pair.

An inversion is fixed exactly when $a(j)=i$, since then $a(i)=j$ as well.
Projection to $j$ bijects the fixed inversions with
$B=\{j\in s\mid a(j)<j\}$, with inverse $j\mapsto(a(j),j)$. These are the
larger endpoints of the two-cycles. On the remaining inversions, each pair
exchanged by $\tau$ contributes $(-1)(-1)=1$. The proof of
`Langlands.Aubert.Twisted.orientationSign_of_involutive` uses `Finset.card_bij'`
for the fixed inversions and `Finset.prod_involution` for this cancellation.
It follows that the orientation sign is $(-1)^{|B|}$.

## Counting orbits under reversal

For $S=\mathrm{Fin}(n-1)$ take $a=$ `roots n`, the reversal of $S$.
The cuts are $s=S\setminus J$, and `reflect s = s` supplies stability.
Put $R=\{i\in s\mid i\le a(i)\}$. This selects every fixed cut and the
smaller endpoint of each two-cycle, hence exactly one member of every orbit.
The sets $R$ and $B$ partition $s$. Multiplying by the sign of the cut degree,
`traceWeight_eq_orbit_sign` gives
\[
  \operatorname{traceWeight}(s)
    =(-1)^{|R|+|B|}(-1)^{|B|}
    =(-1)^{|R|}.
\]
The empty set has weight $1$. The calculation concerns the scalar on a stable
summand and requires no assumption about existence of traces.

For the Borel in $\mathrm{GL}_3$, $J=\varnothing$ and $s=\{0,1\}$. Lean
checks reversal pointwise against the swap and uses that the full set is
stable under a permutation. Finite computation gives one inversion $(0,1)$
and one representative $0$. The inversion count gives orientation sign
$-1$, and applying the orbit formula gives weight $-1$, in agreement with
the even cut degree $2$.
