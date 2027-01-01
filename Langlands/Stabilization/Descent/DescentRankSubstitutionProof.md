# Proof of the substitution criterion

`descentRankSubstitution` proves
[DescentRankSubstitutionStatement](DescentRankSubstitution.md). The
induction ranges come from Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 2, VI.5.8, pp. 703–704. VII.5.9,
pp. 830–832, uses the strict bound to substitute matching germs.
VII.9.7, pp. 931–932, separates the maximal term from the terms on
which this substitution still applies.

## When a component realizes the bound

Write $n=\dim G_{\mathrm{SC}}$ for the host dimension and
$N=\texttt{inductionBound}(T)$. The proof assumes `DescentStrict.Geometry`
for the parameter $p$ and triple $T$. Applying [DescentStrictStatement](DescentStrict.md)
to the [rank](DescentRank.md) and [scale](NonstandardBound.md) hypotheses
gives both the component comparison and the global bound $N\le n$.

In `DescentRank.maximal_iff`, suppose $n>0$ and no maximal component
exists. At each vertex $i$ the scale profile supplied by `Geometry`
identifies the entry in the finite supremum with $\deg(i)\,k.\mathrm{cost}$.
A zero cost gives an entry strictly below $n$. Otherwise the supplied
reduction satisfies the component comparison. Its entry is at most $n$,
and equality would make the reduction saturated. In that case `Geometry`
supplies the full folding and the marking of $p$, contradicting the
absence of a witness to `Maximal`. Thus $N<n$ by `Finset.sup_lt_iff`,
including for an empty diagram since $0<n$.

Conversely, a witness to `Maximal` includes a saturated reduction.
Its total mass equals $n$, so the reverse direction of the component
comparison applies. The scale profile then gives an entry equal to $n$.
Together with $N\le n$ this proves $N=n$.

## The endpoint and finite substitution

For $n>0$, `DescentRank.boundary` deduces that a maximal component forces
$p$ to have exceptional class, since the global bound is strict off the
exceptional locus. It then evaluates the exclusive endpoint `limit`.

* For a quasi-split inner host the endpoint is zero, so no cost qualifies.
* For a particular host outside that case, $N<n$ itself implies $n>0$
  and excludes a maximal component. Conversely, in positive dimension
  the absence of a maximal component excludes equality in $N\le n$.
* For all remaining hosts $N\le n$ gives $N<n+1$, even at $n=0$.

For each row of the finite family, the hypotheses exclude the quasi-split
inner case. In the particular case they give positive dimension and either
nonexceptionality or the absence of a maximal component on that row.
Nonexceptionality also rules out a maximal component by the preceding
implication. Thus every row lies strictly below `limit`. The second part
of [NonstandardSubstitutionStatement](NonstandardSubstitution.md), applied
with `M.Below` at this endpoint, gives equality of the second and first
evaluations row by row and in the sum with the same complex weights.
The geometry and comparison through the indicated range are hypotheses
of this argument. In particular, using the endpoint $n+1$ requires the
comparison at cost $n$ as well.
