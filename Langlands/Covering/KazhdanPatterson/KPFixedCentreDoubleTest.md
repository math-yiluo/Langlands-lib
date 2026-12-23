# Simultaneous nonellipticity at two auxiliary places

Fix a central sector expansion $X$, sector models $\pi_{i,v}$, and a finite
set of places $Y$ containing distinct places $b,w$ and omitting $a$. For a
finite set $s$ of indices, call the type of $i$ **listed at $v$** if
$\pi_{i,v}$ is equivalent to $\pi_{j,v}$ for some $j\in s$.

`IsDoubleTestWitness` is a condition on one member of $X$ derived from
`HasKPCrossComparison.witness`. It requires a weak lift with the fixed
central character that lifts at $a$ and outside $Y$, is nonelliptic at
both $b,w$, and lifts wherever its type is listed away from $b,w$.
At $b,w$ one requires star values at both places, or a star value at
one and an unlisted type at the other. A star value witnesses nonvanishing
on elliptic powers. It does not by definition imply ellipticity of the
component.

`HasOrbitalProducts.double_test` assumes local targets, a unitary central
character, auxiliary discrete series at $a,b,w$, orbital product comparisons
on $Y$, and at most one weak lift in $X$ elliptic at each specified pair
$(a,b)$ and $(a,w)$ separately. It gives either a member of $X$ with no
finite exceptions or, for **every** finite $s$, a double test witness.
The witness may depend on $s$.

For each $v=b,w$, take the set of weak lifts in $X$ elliptic at $a,v$.
It is finite by the competitor bound. `HasFiniteEllipticTypes.avoiding`
gives an elliptic power test at $v$ detecting the target and annihilating
all members of this set that miss the lift at $v$. Enlarge $s$ by the
two sets. The orbital identities apply whenever either prescribed test
is retained. Use `sector_type_tests` for the enlarged list in the
three comparisons of `HasKPCrossComparison.witness`.

The resulting index lifts outside $Y$, so is a weak lift and is elliptic
at $a$. If it were elliptic at either $b$ or $w$, the enlarged list would
contain it. This precludes an unlisted type at either place. Thus both
prescribed tests detect it and its match status is the same at $b,w$.
The annihilation property forces a match at the elliptic place, hence
at both. At every other place its own listing gives the match. This
produces a full lift. Otherwise the index is nonelliptic at both places,
and the detected tests give the required star values. Passing back to
the initial list preserves all the conclusions.
