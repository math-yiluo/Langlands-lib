# Local orders on a diagonal quotient

The local measure reads the discriminant through a valuation on a separable
closure. The degree calculation reads it through an ideal of the quotient
chart. The following comparison uses the normalization of the valuations.

`PrincipalOrders.NormalizedAt` requires a nonnegative additive valuation,
value at least one on the ideal, and an element $y$ of value one.
For a maximal ideal $q$ of a Dedekind domain, `NormalizedAt.value_eq`
identifies the value of a nonzero $a$ with its order $n$ at $q$.
Induction on ideal products gives the lower bound. For the upper bound,
write $(a)=q^n J$. There is $b\in J$ outside $q$ by maximality of $n$.
The centre equals $q$ by maximality of the ideal, so $b$ has value zero
and $y\in q$. Now $a$ divides $y^n b$, which has value $n$.

At the marked point `retainedOrder_ideal` uses the parameter of the line
as $y$. Elements of the maximal ideal have series divisible by $X$.
At a closed branch `ClosedBranch.value_eq` uses the function of value
one supplied by the realization. Deck invariance of a lower function
makes its image Galois fixed, hence in the local field. Its positive
valuation is therefore at least one, including the case of value infinity.

Let $a$ be the nonzero ambient discriminant of a tuple of sections of
scale $m$, let $o$ be the marked place and let $d$ be `projectionDegree`.
`BranchList.totalOrder` gives

$$
\operatorname{ord}_o(a)+\sum_{q\in T}[k(q):k]\operatorname{ord}_q(a)
=m d\,|D.I|.
$$

Indeed, adjoining the rational marked point to the exceptional list
covers every zero without repetition. The residue degree computed at a
listed place is the lower degree of its chosen branch. Apply the
principal ideal colength formula and `lowerDiscriminant_colength`.
