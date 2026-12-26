# Rational descent at noncentral semisimple parts

Arthur, *A stable trace formula II. Global descent*, Proposition 2.1(a),
p. 18, concerns comparison on the admissible extended elliptic set
away from central semisimple parts. Corollary 2.2(a), (2.8), pp. 25–26,
uses the rational sum of §1, (1.4), with endoscopic elliptic coefficients
on the descendants. `InvariantSum.EndoscopicDescent` expresses (2.8)
for a specified sum and coefficient family, together with finiteness of
the support after multiplication by the quotient indicator. It retains
the orbit of distinct local labels and the reciprocal order of the
quotient of rational centralizer points by rational neutral points.

Let `Y` be a measured system over one simultaneous solution `X` of the
coefficient recursion. Assume `DescendantDimensionStatement` and that
the local semisimple part of the ordinary label is noncentral in the
quotient. Every contributing slice uses a bounded representative of
the rational fibre. Centrality of its quotient image would imply local
centrality by `RationalFibre.BoundedRep.central_iff`. Hence the dimension
statement gives the strict alternative of Arthur's induction on p. 15
for every contributing group.

Assume also the induction hypothesis for smaller groups among the
quotient presentations of `X.cases`, and admissibility of the label.
`MeasuredSystem.noncentral_iff` applies `endoscopic_descent_iff` with
the invariant descent, unipotent and recursion lemmas. Thus (2.8) with
finite support is equivalent to equality of the ambient endoscopic and
invariant elliptic coefficients. This holds on the admissible ordinary
basis under the indicated hypotheses, in particular on its extended
elliptic subset. For a quasi-split ambient group the normalization in
Arthur, *A stable trace formula I. General expansions*, §7, (7.3)–(7.4),
pp. 93–94, gives this equality at once. Applying the equivalence proves
(2.8) in that case under the same hypotheses. The existence of the
measured data and the non-quasi-split comparison are separate issues.
