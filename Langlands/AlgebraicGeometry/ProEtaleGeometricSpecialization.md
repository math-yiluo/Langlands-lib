# Geometric specialization on the small pro-étale site

Let \(X\) be a scheme, and let \(s,t\in X\) with
\(t\in\overline{\{s\}}\). For each point take the geometric point
defined by the algebraic closure of its residue field, as in
`CondensedQbarGeometricEvaluation.geometricPoint`. The functor of
lifts to weakly étale \(X\)-schemes gives the corresponding site
point `geometricProEtalePoint`.

`ProEtaleGeometricSpecializationStatement` asserts the existence of
a morphism of site points from the one at \(s\) to the one at \(t\).
Mathlib's category of site points uses the opposite direction for the
underlying natural transformation. Thus for each weakly étale
\(U\to X\) the map of fibres takes a lift \(x:\bar t\to U\) to a
lift \(y:\bar s\to U\). The point of \(U\) defined by \(y\)
specializes to the one defined by \(x\), and the choice commutes
with maps of objects over \(X\).

This is a geometric input to the specialization argument in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Lemma 7.7.5
(p. 130). The formulation on the pro-étale site uses the same
geometric points as the condensed coefficient construction. It
does not assert uniqueness of the site morphism, or identify the
resulting stalk maps with maps of Tate modules.
