# A tame splitting on the Iwahori radical

`kpAffineSplitting` proves `KPAffineSplittingStatement`. Let $I^+$ be the
Iwahori radical of $\mathrm{GL}_{m+1}(F)$ over a nonarchimedean local
field. Suppose a central cover has local splitting data and finite
coefficient group killed by $n$, with $n$ nonzero in the residue field.
There is a compact open subgroup projecting bijectively onto $I^+$.
It is precisely the set of $n$-th powers of elements above $I^+$.
This description makes it independent of the local splitting data.

## Finite quotient argument

The construction applies Schur–Zassenhaus to the inverse image $H$ of
$I^+$ under the projection $f$, after passage to a finite quotient.
The group $H$ is open and compact by `LocalSplitData.isCompact_preimage`.
Choose an open normal subgroup $N$ of $H$ inside the open subgroup on
which the splitting data give injectivity. Write $q:H\to H/N$ and set
$A=q(\ker f)$, using $f$ restricted to $H$.

If $p$ is the residue characteristic then $p$ does not divide $|A|$ by
Cauchy's theorem, since $A$ is killed by $n$. On the other hand,
$(H/N)/A$ is a $p$-group. Indeed for every $y\in H$ the elements
$f(y)^{p^j}$ tend to $1$ by `kpAffine_tendsto`, so some such power belongs
to the open neighbourhood $f(N)$. Then $q(y)^{p^j}$ belongs to $A$.
The order and index of $A$ are coprime. Pull back a complement of $A$
from `Subgroup.exists_right_complement'_of_coprime`. This pullback
contains $N$, projects onto $I^+$, and meets the kernel trivially since
$N$ does. It is closed in the compact group $H$ because it is open.

## Intrinsic description

For any lift above the radical one can choose another lift of the same
matrix inside the complement. Their $n$-th powers agree by
`pow_eq_kpNthPowerLift`. Conversely, take an element in the complement,
extract an $n$-th root of its projection inside the radical by
`kpAffineTamePower`, and lift the root. The power of this lift lies in the
complement and has the desired projection, so injectivity gives equality.
