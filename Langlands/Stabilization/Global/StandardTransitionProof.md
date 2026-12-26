# Solving the standard character equations

`standardTransition` proves `StandardTransitionStatement`. It derives
the integral inverse used on p. 155 of Arthur, *The endoscopic
classification of representations*, §3.5, from the forward character
formula and the finite class and norm hypotheses.

For each index $a$, count the indices in its class whose exponent norm
is at most the norm at $a$. This number decreases strictly on the
remaining constituents. Indeed their lower sets are contained in the
lower set for $a$ and omit $a$. This gives a natural number measure
for induction even though the norm takes real values.

Having obtained inverse rows for the other constituents, form the
finitely supported integral row
\[
 n_a=\delta_a-\sum_{b\in\mathrm{rest}(a)}m(a,b)n_b.
\]
A nonzero coefficient of the sum must occur in one of the rows $n_b$.
The corresponding index is either $b$ or strictly lower than $b$.
Thus it has smaller norm than $a$ and the same ambient coordinate and
class. In particular the subtraction leaves the diagonal entry one.

For any function $f$ evaluate the integral rows by the linear map
which sends each singleton of coefficient one at $a$ to $(Mf)(a)$.
By induction the subtracted rows evaluate to $f(b)$. Their weighted
sum cancels the lower terms of $(Mf)(a)$, giving $f(a)$. Choosing the
rows for all $a$ and expanding the linear evaluation gives `Inverse`.
