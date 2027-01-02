# The weak dimension bound and substitution at equality

`descentWeak` proves [DescentWeakStatement](DescentWeak.md). Its two
conclusions use different bounds. The numerical estimate gives
$N(T)\le n$. For substitution with $n=\dim G_{\rm SC}$, the two
exclusions on the ambient triplet give the cutoff $n+1$, so even a row
with $N(T)=n$ lies strictly below it.

## The component estimate

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.6.1, pp. 375–379, take the maximum of the degree times the
elementary cost over the factors. In `inductionBound` each simple vertex
indexes the component containing it. Repeating a component does not
affect the maximum.

For each vertex, `Weak T n` gives a profile `k`. The first clause of
`NonstandardBoundStatement` identifies the cost of the scales with
`k.cost`. When this cost is zero the weighted contribution is zero,
regardless of the degree. Otherwise `Weak` supplies a reduction `R`
with `Fits k R.host R.copies` and `R.total ≤ n`. The component clause
of `DescentStrictStatement`, applied to `DescentRankStatement` and
`NonstandardBoundStatement`, now gives `degree i * k.cost ≤ n`.
Only the inequality is needed. The proof makes no assumption about
saturation. `Finset.sup_le` combines the estimates without choosing a
maximizer. The empty diagram has supremum zero, and the estimate at
$n=0$ forces $N(T)=0$.

## The odd A endpoint

`DescentRank.oddAEndpoint` checks cases (3) and (7) of III.6.1,
pp. 376, 378–379. As in [NonstandardBound](NonstandardBound.md),
we read the second group in (3) as $B_3$ for the map $C_3\to B_3$.
For $b=(2,2,1)$ the minimum is $1$ at index $2$. Exactly the indices
$0,1$ have twice that scale, giving `Profile b (.CB 3)`. The proof
also evaluates `cost` directly. These same two indices have an entry
strictly below them and no pair satisfies $2b_i<b_j$. Thus the number
of entries above the minimum is $2=3-1$, selecting the branch
$4\cdot 3^2-1=35$.

One copy fits `oddA 3` by `Fits.oddC`, and equal ranks give `Full`.
At degree one the weighted cost is $35=\dim A_5$. It fails the strict
bound at $35$ and satisfies $35<36$. This calculation uses numerical
profiles and dimensions alone. It does not construct a descended pair.

## Substitution on a finite family

Vol. 2, VI.5.8, pp. 703–704, allows the comparison of VI.5.6 through
$\dim G_{\rm SC}$ when `X` is neither quasi-split inner nor particular.
Those hypotheses simplify `limit X` to `X.dimSC + 1`.
`Nat.lt_succ_of_le` then puts every row with `Weak (r j).T X.dimSC`
below `limit X`. The finite-family clause of
`NonstandardSubstitutionStatement` uses these inequalities and the
assumed `M.Below (limit X)` to replace `(r j).second` by `(r j).first`
on each row and in the sum with arbitrary complex weights. This also
allows the empty family. The direction is that of VII.5.9 (1),
pp. 830–831, where the text invokes a strict dimension bound. Here the
weak estimate suffices because VI.5.8 includes equality in this branch.
