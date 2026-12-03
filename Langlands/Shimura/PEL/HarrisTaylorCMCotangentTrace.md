# The contributing pair for the Harris–Taylor central trace

`Langlands.Shimura.HarrisTaylor.finrank_cotangent_of_harris_trace`
computes the rank of the symmetric balanced quotient of a
finite-dimensional representation \(\rho\) over a characteristic-zero
field \(K\). The acting algebra is central simple of dimension \(n^2\)
over a CM number field \(F\) embedded in \(K\). Its involution acts
on \(F\) by complex conjugation. The assumed trace of \(F\) on the
representation is `lieTraceValue L F n`, where \(L\) is an
imaginary quadratic subfield of \(F\).

## Central idempotents and their traces

Let \(c\) denote complex conjugation on the second factor of
\(T=K\otimes_{\mathbb Q} F\), and let \(\mathrm{ev}\) be the
evaluation \(T\to K\) for the given embedding \(F\to K\).
Finite separability supplies a graph idempotent \(e\) satisfying
\(\mathrm{ev}(e)=1\) and \(xe=\mathrm{ev}(x)e\). The conjugate \(ce\)
is the graph idempotent for \(\mathrm{ev}\circ c\).

Let \(s\) be the image in \(T\) of the evaluation graph idempotent
in \(K\otimes_{\mathbb Q}L\). The two evaluation characters there
are distinct. Their graph idempotents are orthogonal and each has
regular trace one because multiplication by a graph idempotent
is a rank-one projector. The algebra has dimension two, so the
complementary idempotent has trace zero and vanishes. This gives
\(s+cs=1\) and \(se=e\).

The quotient map \(r:T\to K\otimes_L F\) sends \(s\) to \(1\) and
\(cs\) and \(ce\) to \(0\). It sends \(e\) to the evaluation
graph idempotent, of regular trace one. Extend the central representation
to \(R\) on \(T\). The assumed trace identity extends by \(K\)-linearity
from pure tensors to

\[
\operatorname{tr}(R(x))
 = n^2\operatorname{Tr}_{\mathrm{reg}}(r(cx))
   + n\,\mathrm{ev}(x) - n\,\mathrm{ev}(cx).
\]

Here \(\operatorname{Tr}_{\mathrm{reg}}\) is the trace of multiplication
on \(K\otimes_L F\). The values at \(s,e,ce\) are
\(n,n,n(n-1)\), respectively. Thus \(R(s-e)\) is an idempotent of
trace zero and vanishes, and \(R(e)\) and \(R(ce)\) have ranks
\(n\) and \(n(n-1)\).

## Application to balanced forms

The balance identity for the \(F\)-action extends to \(T\), with
\(R(cx)\) adjoint to \(R(x)\) for every balanced form. In particular
\(R(ce)\) is adjoint to \(R(e)\). Applying the same identity to \(s\)
and using \(R(s)=R(e)\) shows that \(1-R(e)\) is also adjoint to
\(R(e)\) for those forms. The graph multiplication identities give
the two scalar conditions of `finrank_cotangent_of_pair`, and
the central action gives projectors commuting with the representation.
That theorem yields the dimension \(n-1\).

This calculation specializes the Harris signatures and the central
trace identity to the two projectors used in the balanced quotient.
Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura
Varieties* (2001), §I.7, printed p. 53 (PDF p. 61), gives the
signatures. The trace identity and the splitting of the imaginary
quadratic subfield in deriving the small Lie dimension are in
§III.1, Lemma III.1.2(3) and its proof, printed p. 90
(PDF p. 98), `harris-taylor-2001-geometry-cohomology-simple-shimura`.
