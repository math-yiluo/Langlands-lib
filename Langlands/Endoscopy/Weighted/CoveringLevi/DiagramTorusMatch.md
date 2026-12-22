# A shifted torus exponential and the covering Levi

The [root comparison for a covering Levi](../DiagramLeviRoots.md) requires every symmetric root to lift.
The [full root cover](../DiagramTorusMatch.md) lifts every root.

`DiagramTorusMatch` collects the toral input for the comparison from
(5) to (6) of Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§5.4, pp. 154–155. In the [root chart](../DiagramRootChart.md) it specifies
a rational shift $\epsilon$, a topologically nilpotent $X$ and its
exponential $g$, and the splitting of the first coordinates $(x,y)$.
The character differentials at $X$ must agree with these coordinates.
The centralizer root list is prescribed at $\epsilon$ and the shifted
group point $\epsilon g$ must be regular. The analytic inputs include
`TorusExponentialStatement` and its field and group hypotheses.

`point_mul` evaluates an arbitrary character at $\epsilon g$ by
multiplicativity and the power series for its value at $g$. At zero
the series is one since every term except the constant term vanishes.
The [ambient regularity theorem](../DiagramAmbientRegularProof.md) therefore
gives `regular_points` for the first coordinates, the barred coordinates
and the full second coordinates with **any** final central shift.
The zero shift and the embedding of the covering Levi roots give `cover_regular_of_levi`.

For a specified folding and `DiagramLeviRoots`, `leviOrbit` uses the barred
coordinates in the [Lie factor](DiagramLieFactor.md). The matched
coordinate lemma puts all required linear forms in their root fields.
The rational realization of the orbit, its Lie splitting and character
are further inputs. This construction concerns one matching torus.
