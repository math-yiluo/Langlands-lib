# Exhausting two sets of endpoints

Fix integral maps $D_j:V_{d+j+d}\to V_j$ and a rank $m$. The initial
finite sets $S,T$ label occurrences, so distinct labels can give the same
class. `PairRule` requires the following identity for each $s\subseteq S$,
$t\subseteq T$ of equal size $r$ and each $j$ with $d+j+d=m+2dr$.

$$
 D_j x_{s,t}(d+j+d)=\sum_{i\in s}\sum_{l\in t}
   x_{s\setminus\{i\},t\setminus\{l\}}(j).
$$

Only the indicated ranks of the family $x$ enter. For $r=0$ the identity
requires vanishing if $m$ admits a further step.

`PairRule.power_add` takes $r+a$ steps to any rank $b$. It gives
$(r!)^2$ times the order $a$ power from the empty state in rank $m$ to
$b$. The proof uses `power_succ`, linearity and induction on $r$.
With $r+1$ labels on each side each summand has the same value by
induction. Summing gives the factor $(r+1)^2$ even when some labels
refer to equal factors. `top` takes $a=0$ and $b=m$. In `above` the
first step from the empty state vanishes, or the ranks already force
the power to vanish.

This is an internal count for the ordinary general linear calculation
preceding Lemma C.3.1 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
arXiv:2410.13504v3. The two ends of a segment product motivate the two
independent choices. The result assumes the one-step formula. Its
coefficient concerns integral iteration, before division by a factorial
or passage to a twisted trace.
