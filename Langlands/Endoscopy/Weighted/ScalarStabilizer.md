# Compatible charts for ambient stabilizers

Suppose \(i:M\to G\) and \(j:M'\to G'\) are closed inclusions over
local fields \(F\subseteq K\), identified over \(K\) by a `LeviExtension`
\(E\). Let \(y\in\operatorname{Lie}(M)(F)\), put \(x=di(y)\), and
let \(z=\operatorname{Ad}(r)E_{\rm Lie}(x)\) for \(r=j(n)\) with
\(n\in M'(K)\). Suppose the ambient stabilizers of \(x\) and \(z\)
are contained in the respective Levi images on rational points.

For a closed representative \(a:T\to M\) of the Lie centralizer of
\(y\), `LeviExtension.stabilizerCharts` constructs a pair of topological
group isomorphisms
\[
 p:T(F)\simeq G(F)_x,\qquad q:T_K(K)\simeq G'(K)_z.
\]
The defining compatibility in `LeviExtension.StabilizerCharts` is
\[
 r E_{\rm pt}(p(t))=q(t_K)r.
\]
Here \(t_K\) denotes scalar extension, and \(E_{\rm pt}\) includes the
specified identification of \(G_K\) with \(G'\).

The proof uses `LocalOrbit.ambient_stabilizer` first for \(a\), then
for its scalar extension. The latter represents the centralizer of
the extended vector by `Lie.elementCentralizer_fieldBaseChange`.
The differential of the commutative square of Levi inclusions sends
this vector to \(E_{\rm Lie}(x)\). Its stabilizer lies in the image
of \(M_K(K)\) since conjugating by \(r\) takes it into \(j(M'(K))\)
and \(r\) itself is in that subgroup. Composing the second chart
with `stabilizerConj` gives \(q\). Naturality of extension on points
and the same commutative square give the compatibility formula.
