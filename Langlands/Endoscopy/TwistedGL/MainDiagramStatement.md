# The twisted operator on the standard module and its quotient

This is the main diagram of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Theorem
3.4.2, pp. 70–77, in the realization of §3.3, pp. 67–69. The statement
uses positive rank over a nonarchimedean field of characteristic zero,
a continuous involutive field automorphism \(c\), a \(c\)-invariant
unitary additive character and its self-dual measure. The pinned action
is `glTwist c n hc`.

## The two vertical maps

Take the discrete series attached to the centered strings. Write
\(\delta\) for `weightBlocks`, \(v\) for the row weights, and \(r\) for
`secondOrder`, reading the first list in globally decreasing order with
the prescribed tie break. `MainDiagramStatement` asserts existence of
regular normalized presentations \(Q\) for the row reversals and uniqueness
with existence of the normalized reordering value \(R\). For every such
choice the projection is
\[
 d=\underbrace{\operatorname{rowQuotient}(Q,0)}_{\text{onto the induced row images}}
       \circ\underbrace{R}_{\text{global order to row order}}.
\]
This is `langlandsProjection`. The assertion `IsStandardProjection d`
includes surjectivity, the irreducible head and the one-dimensional
intertwining space to that quotient.

## The horizontal maps

Let \(\sigma\) match the reversed outer blocks and opposite weight widths
as in `Strings.Matches`. There is a permutation \(\rho\) representing its
refinement on the reversed first list. The permutation
\(r^{-1}\rho\theta(r)\) on the reversed global list induces the coordinate
permutation `wPrime`. This gives the direction \(\theta(M)\to M\).

The inducing quotients are the row images \(J_i\) with their actual maps
\(q_i\). The assertion supplies the pinned and permuted data
\((\delta',J',q')\) of `IsMatchedRows`. For **any** choice of equivalences
\(e_{ia}:\delta'_{ia}\to\delta_{ia}\), `TwistedDiagram` asserts that there
is a unique family \(b_i:J'_i\to J_i\) with
\[
 b_i q'_i=q_i I_{v_i}(e_i).
\]
`IsRowDescent` writes this formula using `yEquiv` to pass between the real
and complex models. The upper equivalences \(e_2\) are the very same
\(e_{ia}\) read in global order. Matching dimensions alone does not give
representation equivalences. Their choice is input to the comparison.
The formulation allows a common Whittaker normalization and makes no
claim that arbitrary choices preserve a Whittaker functional.

`IsTwistedValue` specifies a linear equivalence by the composite of pinned
pullback, the normalized intertwiner with target identified by equality,
and the induced map of the given block equivalences. In this notation the
two operators have the form
\[
 U=I(e_2) R_{\theta(P_2)}(r^{-1}\rho\theta(r))\,\theta^*,\qquad
 V=I(b) R_{\theta(P)}(\sigma)\,\theta^*.
\]
`ComparesProjection` asserts existence and uniqueness of both, covariance
for the pinned action, and
\[
                         d(Uf)=V(df)
\]
for every section \(f\) of the global standard module. This compares the
full composites. There is no hypothesis on a horizontal value at the
intermediate row order, where the auxiliary intertwiner can have a pole
as in Example 3.4.3, pp. 77–78.
