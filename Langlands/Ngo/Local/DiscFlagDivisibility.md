# Divisibility on a flag lattice after clearing denominators

`Langlands.Ngo.Local.DiscFlagDivisibilityStatement` gives the pairing
bound for the span of a set $T$ of vectors over $O=K[[X]]$. The split
pinning, finite Lie coordinates and invariant symmetric form with skew
adjoint differentials are as in `DiscFlagIsotropyStatement`.

Use coefficient maps $j:O\to A$, $i:A\hookrightarrow E$ and $r:A\to L$
over $k$, with $K/k$ a field extension, $E$ a field, $L$ nonzero and
$j(X)\ne0$. Write $f=ij$. For a Lie vector $Y$ over $O$, assume $rjY$
is in the positive Borel Lie algebra, and fix a frame $a\in G(E)$ carrying
$Z=ijY$ into that Lie algebra by the adjoint action.

For some natural number $h$, assume each generator $u$ satisfies
$f(u)=f(X)^h x$ in the chosen coordinates. The normalized vector $x$ must
satisfy the two conditions of `DiscFlagIsotropyStatement` in this frame.
An integral correction reducing into the Borel Lie algebra brings the
difference into the Borel Lie algebra after transport by $a$. Also $[Z,x]$
lifts to a vector over $A$ reducing into the unipotent Lie algebra.
Then on the entire $O$-span of $T$ the scalar $S(u,[Y,v])$ is divisible
by $X^{2h+1}$, with the bracket computed by the adjoint tangent matrix.

This is a derived step for the local fixed flag dimension problem of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.7, pp. 46–47.
The two cleared denominators account for $2h$. Vanishing after reduction
of the normalized pairing supplies the additional power, giving exactly
the divisibility hypothesis in `DiscFlagDirectionsStatement`. This argument
allows ramification in $j$.
