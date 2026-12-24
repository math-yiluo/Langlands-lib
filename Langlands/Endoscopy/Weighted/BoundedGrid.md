# Specializing polynomial systems of bounded degree

Write $Z$ for auxiliary variables and $Y$ for parameters. Take a finite
family $g_i$ of polynomials over a countable field $K$, together with a
polynomial $f$, all in the variables $(Z,Y)$ and of total degree at most
$d$. For a tuple $Y$ in an extension field, `GridSpecialization.Avoids`
means that every tuple $Z$ in that field satisfying $g_i(Z,Y)=0$ for all
$i$ satisfies $f(Z,Y)=0$ too.

`GridSpecialization.bounded` gives a bound $q$ uniform in $K$ and the
coefficients for fixed finite variable and equation index types and fixed
$d$. Suppose avoidance holds when $Y$ is algebraically independent over
$K$ in any extension field in the maximum universe of these index types.
Every finite $T\subseteq K$ of cardinality greater than $q$ then contains
the entries of a single tuple $y$ for which avoidance holds over all
extension fields in the chosen target universe. In particular one may
use a finite subfield for $T$ while the coefficients are in a larger
finite field. This is useful for choosing rational parameters on a
family whose equations are expressed over a splitting field.

## Proof

The implementation puts a separate formal coefficient on every monomial
in the finite box where each exponent is at most $d$. There is one
such polynomial for each equation and one more for $f$. All actual
supports lie in this box since each exponent is at most the corresponding
individual degree, which is at most the total degree. Over $\mathbb Z$,
adjoin the coefficient variables and also countably many extra variables.
Evaluate the latter along a surjection $\mathbb N\to K$ and the former
at the desired coefficients. This gives a surjection of the coefficient
ring onto $K$ realizing the prescribed polynomials, including their zero
coefficients.

The equivalence `sumAlgEquiv` writes the system as polynomials in $Z$
with coefficients polynomial in $Y$. Checking the two evaluation maps on
constants and variables identifies `Avoids` with `GridSpecialization.Excludes`
for the formal system. Apply `GridSpecialization.specialize` to this one
system and use the evaluation identity both for the generic tuple and for
the chosen point of the grid. The resulting bound thus depends only on
the formal system.
