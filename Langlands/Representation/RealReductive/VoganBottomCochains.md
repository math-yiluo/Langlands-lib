# Bottom multiplicity in the compact cochains

Let $B=L\cap K$ and let $S$ be the dimension of the compact nilradical.
Fix the root geometry and a `BottomTest` for $\mu,\tau$ at the bottom
value. Let $W$ have the prescribed grading scalar and $V$ be a
determinant twist of its inflation. Write $C$ for the compact Levi
finite part of coinduction from $V$. The complex considered here has
coefficients $\operatorname{Hom}(\tau,C)$ for the compact intermediate pair.

`compactCochains_eq_bot` shows that the cochains vanish in degrees
other than $S$. Indeed, they satisfy the grading identity, and the
extremal grading estimate forces a nonzero cochain to have degree $S$.
`compactCochains_equiv` gives a linear equivalence in degree $S$ with
$\operatorname{Hom}_B(\mu,W)$. These are statements about the cochain
spaces themselves.

Choose a trivialization of the determinant twist. `cochainEval` takes
the value on the compact nilradical basis, restricts to the twisted
copy of $\mu$, evaluates at the unit of the enveloping algebra, and
applies this trivialization. The determinant of the compact nilradical
and the transfer determinant multiply to the full nilradical
determinant. Cancelling it proves equivariance. If this map kills a
cochain, the determinant formula for alternating forms gives vanishing
on every tuple in the compact nilradical after restriction and
evaluation. The nonzero tuple supplied by the grading estimate then
rules out a nonzero cochain.

For surjectivity, `extendCoefficient` composes the projection onto the
twisted type with the given intertwiner, the inverse trivialization and
the constant section of coinduction. Multiply by the normalized volume
form. The projection and the volume contribute the two determinant
factors needed for equivariance, and the volume gives horizontality.
Evaluation recovers the original intertwiner because the volume is one
on the chosen basis and both the projection and evaluation on constants
are left inverses.
