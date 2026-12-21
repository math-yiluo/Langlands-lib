# Ordinary and scaled families for unit root values

`UnitCorrection` isolates the calculation of the lemma in Mœglin and
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.9, pp. 212–213, including the ratios in (7)–(9).

The field is nonarchimedean local of characteristic zero, with residue
characteristic $p>6$. Since $p$ is prime this excludes exactly $2,3,5$.
The absolute roots $R$ of the centralizer are first restricted to its Levi
split centre $a$, then to the twisted split centre $b\subseteq a$. The
nonzero first restrictions, taken without multiplicity, form $U$. Scaling
absolute roots by $B(\alpha)^{-1}$ before the first restriction gives $T$.
The values of $B$ on $R$ are positive rationals of absolute value one in $F$.

The statement takes three further inputs.

* All ordinary roots on each positive rational ray are positive integral
  multiples of a common ordinary root on that ray, with multipliers at most
  six. This is the part of the argument using the description of root
  intervals and the bound from the classification of root systems.
* Rational character coordinates on the nonzero second restrictions respect
  positive rational scaling whenever both arguments are present.
* The coefficient sums on each positive rational ray in $a$ agree for
  $(T,\rho)$ and $(U,\tau)$, as in the comparison used for II.1.9(4).

Clearing the two $B$ factors in any ratio on a common ray in $T\cup U$
leaves a quotient of two positive integers at most six. Thus the ratio is a
unit in $F$. The statement deduces that the entire families of correction
factors coincide near the identity and that the general-position filters
agree. The equality uses the representatives `rationalBase` and
`rootCorrection` even on the walls, where the latter uses Lean's total
logarithm. The final consequence concerns only limits taken off the walls.
For any common numerical input $J$ and ambient roots $L$, the two
`correctedLimit` values agree. This equality of `limUnder` values makes no
separate convergence assertion. Passing to orbital integrals also requires
the equisingular identification and existence of their limits.
