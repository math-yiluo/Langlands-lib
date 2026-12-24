# From equisingular support to ambient regular rows

Arthur's *A stable trace formula III*, §3, pp. 30–31, evaluates the
expansions (3.3) at regular points of a Levi that are also regular in
the ambient group. The weighted expansions in `GermCentre.Expansion`
are formulated on distributions in the style of Mœglin–Waldspurger,
vol. 1, II.2. This lemma relates the two domains in the nonarchimedean
setting. It works for the twisted source spaces as well, so it applies
with the identity twist.

Let \(M\) be a source Levi of \(X\) over a nonarchimedean local field
of characteristic zero. If \(i\) is strongly regular in both spaces,
its rational conjugacy class \(O\) is equisingular. The normalized
orbital evaluation at \(i\) belongs to `sourceOver M O`, `regularGeom L`
and `equisingularSupport L`.

For a germ centre \(D\) of \(M\), `RegularEquisingularStatement` also
asserts that the evaluations approach `D.near (equisingularSupport L)`
when their parameters approach \(D.c\) through these common regular
indices. Thus any testwise eventual assertion on that distribution
filter restricts to a testwise eventual assertion on the regular rows.
This is a domain restriction and uses no weighted identity.
