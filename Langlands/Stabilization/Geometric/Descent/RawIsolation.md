# Isolating a label in the invariant elliptic expansion

This is a linear algebra step in using James Arthur, *A stable trace formula I.
General expansions*, (1.4) and (2.4)–(2.6), for the rational formula of
*A stable trace formula II. Global descent*, (1.4).

`RawInvariant.TestExpansion` is an input on admissible tests. `Contributes`
selects measured rows with the prescribed raw scalar, a rational pair meeting
the outside levels, nonzero semisimple weight, nonzero raw scalar and an
admissible label. We assume their labels are discrete on test supports.
For each admissible test $t$ we assume the invariant elliptic form is a finite sum

$$
\sum_y |U_y|^{-1} a_y O_y(t).
$$

Here $U_y$ is the central-unit stabilizer of the pair and $O_y$ uses the row's
quotient measure. The finite set can depend on $t$. It consists of contributing
rows, includes at most one row per simultaneous rational class, and represents
the class of every contributing row whose orbital integral on $t$ is nonzero.
The input therefore includes the support restriction and the validity of
omitting every other term. It does not assert an expansion at any one label.
In the normalization of (2.4), $a_y$ already includes the weight and division
by the rational component stabilizer of the unipotent class. Division by
$|U_y|$ in (2.6) is additional. The definition treats $a_y$ as given and
does not prove its descent formula.

`separate` assumes local variation at the elliptic range. In the semisimple
block of an admissible label $e$, discreteness and localization give only
finitely many competing indices from a prescribed discrete set. Linear
independence puts the functional at $e$ outside their span. Double
annihilation for this finite dimensional span gives a separating vector.
After scaling, local variation realizes the prescribed values by an
admissible test. Localization kills indices outside its support bound.

`isolate` adds the support of the elliptic coefficient family to the
prescribed set, using `FormSupport`. The invariant form on the resulting
test $g$ equals $a_{\rm ell}(e)$ by the localized block expansion.
`TestExpansion.atLabel` now applies the assumed test formula. At label $e$,
$O_y(g)$ equals the nonzero measure ratio of the row. Thus all contributing
classes at $e$ occur, and equality of rational classes preserves the label.
Elsewhere the summands vanish. Filtering the finite sum gives exactly the
sum of `InvariantRow.mass` at $e$, including the measure ratio once.
