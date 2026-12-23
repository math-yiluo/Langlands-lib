# Full fixers in the Levi of a parabolic at a position

`LeviFixesStatement` states that for a parabolic `J` of an inherited
realization `Y` and a position `v` of its transport `t`, a rational point
\(x\) of the Levi satisfies

\[
 \texttt{J.L.Fixes v x} \iff \texttt{Y.C.Fixes v (rationalPoints.map J.l x)}.
\]

So the full fixer of `v` in the Levi is the preimage of the full fixer of `v`
in the group. The hypotheses on the residue characteristic, the rank,
invariance and the positions `v₀`, `v` are those of the other descent
statements of this family. The module states this and does not prove it.

## Mathematics

`Chart.Fixes v g` (`FacetBase`) asks that \(g\) have zero valuation height
and that \(\operatorname{Ad}(g)\) preserve the filtration `splitBound v d`
of the geometric Lie algebra for every depth \(d\). For the Levi
\(L \subseteq G\) of a rational parabolic and a point \(v\) of the common
apartment, this is the classical equality \(L(F) \cap G(F)_v = L(F)_v\) of
stabilizers in the buildings of \(L\) and \(G\). The heights correspond
because a bounded subgroup of \(L(F)\) has trivial image under every
\(|\chi|\).

The Library proves the analogous equivalence at the special point `v₀` as
`Chart.fixes_iff_of_leviBase` (`FacetLeviBase`), assuming
`LeviBaseStatement` and using the integral model of `Chart.Base v₀`. At a
general position no such model is attached.

## Use

The cell computation of Waldspurger, *Endoscopie et changement de
caractéristique, intégrales orbitales pondérées*, §5.3(3)–(9), integrates
over compacts of the Levi at the position `v`. The inclusion
`Slice.inclusion` (`FacetLeviSlice`) of such a compact into the compact of
the group, and the volume identity `Slice.leviMass_eq_volume`, take exactly
this compatibility as a hypothesis.
