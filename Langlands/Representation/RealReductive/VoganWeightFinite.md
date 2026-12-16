# Descent with finitely many tests and increments

For a finite set $R$ of tests and a nonempty family of real score
functions on $R$, a `PeakStep` at a maximizer $x$ replaces $f$ by $g$.
It requires $g(y)\le f(x)$ at every test, with equality allowed only if
$f(y)=f(x)$, and requires $g(x)<f(x)$. All differences $f(y)-g(y)$ must
belong to a fixed set $\Delta$.

`exists_nonpositive` assumes $\Delta$ finite and a step available within
the family at each maximizer of positive score. It concludes that one
member of the family has nonpositive scores at all tests.

Suppose otherwise. Choose a maximizer and a step for every member. The
peak is nonincreasing under iteration. The score at the chosen maximizer
of any starting member stays strictly below the starting peak at every
later iterate. Indeed, as long as the peak stays the same, equality at
any test would require equality there one step earlier. Once the peak has
dropped, the bound alone suffices.

Over at most $|R|$ steps the difference in the score at any fixed test
lies in a finite set of sums of increments. Its positive values have a
uniform positive lower bound $\varepsilon$. This also holds vacuously if
there are no positive values. Choose a starting member with peak less
than $\varepsilon$ above the infimum, which exists because the peaks are
positive. Among the first $|R|+1$ members, including the starting one,
two chosen maximizers coincide. By strict decrease at that test the
two peaks differ by at least $\varepsilon$, a contradiction.

This is an internal finite descent argument for the weight inequalities.
Its finiteness hypotheses concern the tests and single-step differences,
allowing an infinite family of weights with real evaluations.
