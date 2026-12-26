# Special positions under restriction to a rational Levi

`Facet.LeviSpecialStatement` asserts that the speciality of a position is
inherited by a rational Levi. It isolates the `special` field of the base
whose existence `Facet.LeviBaseStatement` (module `FacetLeviBase`) asserts.
This file states the assertion and does not prove it.

## Statement

The hypotheses are those of `LeviBaseStatement`:

- the good characteristic and rank bounds (`WaldspurgerGood N (ringChar k)`,
  `Module.finrank ℤ D.X ≤ N`);
- a position `t.Position v₀`;
- an ambient chart `C : Chart R P` that realizes `t` and is normalized by the
  words `W`;
- a chart `L : Chart T P` with `C.Restricts L s l`, where
  \(l : L \to G\) is the Levi of a rational parabolic subgroup
  (`IsParabolicSubgroup p`, `IsRationalLeviSubgroup j`, `j ≫ p = l`).

If the ambient chart has a special base at \(v_0\)
(`Nonempty (C.Base v₀)`), then `L.Special v₀` holds. So \(L\) has a maximal
split torus whose geometric points lie in the torus of the chart `L`, and
every rational point of \(L\) that normalizes this torus acts on it by
conjugation exactly as some element of the reflection subgroup
`L.reflectionGroup v₀` that satisfies `L.Fixes v₀`.

## Mathematical origin

This is a derived assertion from Bruhat–Tits theory. In Bruhat and Tits,
*Groupes réductifs sur un corps local I* (Publ. Math. IHÉS 41, 1972), a point
\(x\) of an apartment is *special* (1.3.7) if every wall of the apartment is
parallel to a wall through \(x\). Proportional roots \(a\) and \(2a\) give
parallel walls, so this is one condition per root direction.

The same notion in terms of the valued root datum takes \(x\) as the origin of
the valuation. Definition (6.2.13) calls the valuation special when
\(0\in\Gamma_a\) for every non-divisible root \(a\), that is, every root with
\(a/2\) not a root (notation of §6, p. 107). Here \(\Gamma_a\) is the set of
values of the valuation on \(U_a\smallsetminus\{1\}\) (6.2.2), and by (6.2.14)
it suffices to test the simple roots.

Speciality need not provide an affine root of gradient \(2a\) that vanishes at
\(x\), for a divisible root \(2a\). By (6.2.2), \(\Gamma_a\) is the union of
\(\Gamma'_a\) and \(\frac12\Gamma_{2a}\). In nonreduced relative root systems the
wall through \(x\) in the direction of \(a\) can come from \(\Gamma'_a\) alone.

Let \(S\) be a maximal split torus of \(G\) whose apartment contains \(v_0\),
and let \(L\) be a rational Levi containing \(S\). Then \(S\) is a maximal split
torus of \(L\). The relative roots of \(L\) are the relative roots of \(G\) that
are trivial on the split centre of \(L\). So together with a root \(a\), every
root proportional to \(a\) is a root of \(L\): the Levi keeps complete root
directions. The root subgroups of \(L\) are those of \(G\) for the roots of
\(L\), with the same valuation. So the walls of the apartment of \(L\) are the
walls of \(G\) whose direction is that of a root of \(L\). Suppose \(v_0\) is
special for \(G\). Then every wall of \(L\) is parallel to a wall of \(G\)
through \(v_0\) with the same direction, and that wall is a wall of \(L\). So
\(v_0\) is special for \(L\).

`Chart.Special` expresses speciality as the lifting of the relative Weyl group
into the reflection subgroup. Let \(a\) be a non-divisible root of \(L\). The
wall through \(v_0\) in its direction gives some \(u\in U_a\smallsetminus\{1\}\)
whose value lies at the level of that wall. By (6.1.2)(2) there are
\(u',u''\in U_{-a}\) such that \(m(u)=u'^{-1}uu''^{-1}\) normalizes the torus and
acts on it by the reflection \(r_a\). By axiom (V5) of (6.2.1), \(u'\) and
\(u''\) have the opposite value \(-\varphi_a(u)\), so they lie at the level of
the same wall. Hence \(u\), \(u'\) and \(u''\) are root-group elements of \(L\)
that fix \(v_0\) and act unipotently on the Lie algebra. Then \(m(u)\) lies in
the reflection subgroup of \(L\). The reflection for a divisible root \(2a\) is
\(r_a\), so the same representative serves for it.

The Library reduction `Chart.special_of_reflectionData` (module
`FacetSpecialReduction`) turns one normalizing reflection representative per
relative root, lying in the reflection subgroup, into `Chart.Special`. The
reduction `Chart.special_of_oppositeFactorPairs` in the same module asks for
more. It needs a nontrivial point and opposite factors fixing the position in
the root subgroup of every relative root, including the divisible ones, and
speciality need not supply this.

The hypothesis `Nonempty (C.Base v₀)` contains `C.Special v₀` and in addition
identifies the full fixer of the ambient chart with the integral points of a
model. This makes the statement as weak as `LeviBaseStatement` requires.
