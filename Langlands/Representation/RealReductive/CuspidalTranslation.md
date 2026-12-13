# Translating cusp forms to the identity

Wallach, *Real Reductive Groups I* (1988), §7.6.6, printed p. 257, uses
right translates to pass from vanishing at the identity to pointwise
vanishing. `IsFullGroupCuspForm.eq_zero_of_vanish_one` uses left translates
since the smoothness charts are $X\mapsto g\exp X$.

For `cuspLeftTranslate` $f_a(x)=f(ax)$, left-invariant derivatives commute with translation.
Each right-invariant derivative in direction $X$ becomes a derivative
in direction $\operatorname{Ad}(a)X$ evaluated at $ax$, by conjugation
of the exponential. Induction on the two words gives this formula for
`mixedInvariantDerivative_mul_left`. The spherical weight at $ax$ is
bounded by a constant times the weight at $x$ by
`hasCompactTranslateBounds_sphericalWeight` on the two singletons
$\{a\}$ and $\{1\}$. This proves finiteness of every mixed seminorm of
$f_a$ for the original Iwasawa coordinates.

In the full group, the translating element lies in ${}^0G$. The
nilradical integrals for $f_a(xny)$ are exactly those for $f((ax)ny)$,
including absolute convergence. Thus $f_a$ remains cuspidal, and
$f_a(1)=f(a)$ for every $a$ in the group.
