# Rational descent with independent choices of Jordan basis

`PointedOrbitData.eventually_reduction` gives a sufficient criterion for
the noncentral part of (2.8) in James Arthur, *A stable trace formula II.
Global descent formulas*, §2, Proposition 2.1 and Corollary 2.2(a),
pp. 18–26. It uses §1, pp. 11–16, for the Jordan bases, (1.4), the
induction and (1.8). The projection and elliptic recursion are those
of *A stable trace formula I. General expansions*, §2 (2.4)–(2.6)
and §7 (7.1)–(7.4).

## What can vary

Fix the central extension, places, resolved coefficient system and
raw families. For an invariant label \(e\) with semisimple part \(c\),
`PointedOrbitData` requires admissibility and projection of the raw
family at the nonunipotent elliptic labels over \(c\). The raw source
supplies projection at the remaining elliptic labels over \(c\).
For each rational class admitting a bounded lift, require one lift,
a basis change preserving the vector of \(e\) in its block and a
system slice in that basis. The slice must have `ComparisonInputs`
for the original raw family and levels, including the local finiteness,
representative ratios and ordinary raw descent.

A `Selection` gives a function \(g\) on rational classes over \(c\).
At each class admitting a bounded lift its value comes from some such
choices and any unipotent coordinate realizing the retained form.
It is the sum of descendant endoscopic elliptic coefficients over
the distinct translates in the local component orbit, divided by
\(\lvert\bar G_{d,+}(F)/\bar G_d(F)\rvert\). The denominator uses the
quotient of rational points. Neither the other nonorbital vectors of
the adapted bases nor their indexing have to agree across classes.

## Identifying the terms

The calculation assumes `DescendantLevelsStatement`,
`UnipotentRawProjectionStatement`, `DescendantDimensionStatement`,
noncentrality in the quotient and the smaller unipotent comparison.
`selection_iff` uses `PointedBlock.eq_orbit` to identify every selected
value at a bounded class with the original raw fibre mass. Conversely
the cover and the Jordan coordinate of each slice realize that mass.
Any nonzero mass gives a bounded lift, so extension by zero away from
these classes gives a unique selection.

The quotient weight is independent of the rational representative.
For sufficiently large \(S\) every nonzero weight gives a bounded lift,
uniformly for the given extension. Thus multiplying the selection by
the weights recovers the finitely supported function of raw masses.
Summing gives the invariant coefficient.

## Comparing the ambient coefficients

The final theorem uses universe-zero data, the indicated central and
character reductions and the strict induction hypothesis in the
resolved system. It treats every noncentral label in
\(\Gamma_{\rm ell}^{\mathcal E}\) with the preceding inputs.
For quasi-split \(G\), the invariant and endoscopic elliptic
coefficients agree by the recursion.

In the other case the theorem needs invariance of derived dimension
under the extension, a trace system, `InvariantLeviTransportStatement`
and the character projection data, including cuts on exceptional test
pairs. On the non-quasi-split extension with simply connected derived
group and trivial central datum it uses the noncentral case of (1.8),
expressed by a measured system satisfying `SingleDescent` at each
admissible noncentral extended elliptic label. Strict induction passes
to the extension by equality of derived dimensions. The single
coordinate sum gives the comparison there. Character projection and
the trace identities then give the comparison downstairs.

Consequently every selection gives, for arbitrary rational
representatives \(z_d\) and the image levels,

\[
 a_{\rm ell}^G(e)
   = \sum_{d\mapsto c} i(S,z_d)\,g(d)
   = a_{\rm ell}^{G,\mathcal E}(e)
\]

with finite weighted support. This is a reduction to the stated
inputs. It leaves the simply connected descent and the construction of
the trace, character and local comparison data open.
