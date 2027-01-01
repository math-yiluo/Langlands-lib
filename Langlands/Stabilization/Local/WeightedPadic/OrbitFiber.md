# Admissible fibers on a parabolic quotient

This is a reduction for the proper-orbit calculation. It combines the clopen
projection argument of `OrbitImprimitivity` with the normalized trace computation
of `OrbitInductionTrace`. The key point is that the admissible fiber for the
parabolic already factors through its Levi quotient.

## Contraction and admissibility

For a smooth vector $v$ fixed by $J$, consider $v_n=\tau(c^{-n})v$.
Assume that for some open subgroup $K$, all sufficiently large $n$ have
$c^n K c^{-n}\subseteq J$ and $c^n u c^{-n}\in J$. Then a tail of the sequence
lies in $V^K$ and is fixed by $u$. Its span is finite dimensional by admissibility.
The injective operator $\tau(c^{-1})$ preserves this span, so acts surjectively
on it. Working backwards shows $v$ lies there, hence is fixed by $u$.

The parabolic case uses the cocharacter defining the given chart. Its values
centralize the Levi. For the contracting value $c$, the conjugations by $c^n$
converge to the identity element on the unipotent radical jointly in $n$ and
the radical point, by `tendsto_cocharPoint_pow_conj`. Use this at the point $u$
and at the identity. The residual radical coordinate of a parabolic element $p$
is the inverse of its Levi projection times $p$, so depends continuously on $p$.
Thus for $p$ in a sufficiently small open subgroup and all sufficiently large
$n$ its conjugated radical coordinate lies in $J$. Intersect this subgroup
with the preimage of $J$ under the Levi projection followed by inclusion.
This gives precisely the control on $K$ used above.

## Recovering the normalized trace

The fiber at the identity coset is admissible by `Cuts.admissible`. Its action
restricted to the Levi is smooth and remains admissible, since vectors fixed
by an open subgroup of the Levi are fixed by its full preimage in the parabolic.
Twist this Levi action by the character $r(1)/r(m)$ from `SourceJacquetActionProof`.
Preservation of the kernel of evaluation by $\rho(z)A$ gives the operator on
the fiber after dividing by $r(1)$. The section lifting and separation results
supply `EvaluationModel`, so its trace formula applies. The chart identity at
the origin and invariance of $r$ under the Levi automorphism give the twisted
intertwining relation on the fiber. Unimodularity and the integrated pullback
formula give covariance of its distribution.

If the fiber distribution vanishes then its induction vanishes. Otherwise
evaluate covariance on a test function with nonzero trace. A fixed central
element has trivial twisted conjugation, forcing its character value to be one.
The norm condition follows by restriction of the ambient character. This proves
`trace_of_cuts` without any irreducibility or invertibility assumption.
