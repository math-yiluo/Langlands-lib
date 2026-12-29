# Proof of the conjugation of Arthur's normalized operators for quasi-split unitary groups

The theorem `unitaryNormalizedConjugation` proves
`Langlands.Endoscopy.GenericIntertwining.UnitaryNormalizedConjugationStatement.{u, v, w, y}`.
Let \(G\) be `QuasiSplitUnitary.points F E b n`, and let the lift `x : Lift (std c) (std c')`
have representative \(\tilde x\) in the compact open subgroup \(K\). Its matrix is the
type \(A\) Tits matrix of \(a\). For the families \(J,J'\) in the statement, take the
normalized values \(R,R'\) at \(s_0\) using the given weight data and their transport by
\(a\), respectively. Then
\[
L(\tilde x)\circ R_{Q'|Q}
= R'_{\tilde xQ'\tilde x^{-1}|\tilde xQ\tilde x^{-1}}\circ L(\tilde x).
\]
The statement's Markdown gives the conventions for the quotient integral, normalization
and left translation in Arthur (2013) §2.3, Mok §3.3 and
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin §A.6.

## Structure of the proof

The final theorem is
`unitaryNormalizedConjugation_of_measureTransport unitaryArthurMeasureTransport`, where
`unitaryArthurMeasureTransport : UnitaryArthurMeasureTransportStatement` is proved in the
module `Langlands.Endoscopy.GenericIntertwining.UnitaryArthurMeasureTransportProof`.
The reduction applies `SameLeviFamily.conjugates_normalizedValue_of_realizesOn` from
`ConjugateComparison`. Write \(M,M'\) for the standard Levis of \(c,c'\) and
\(S,S'\) for `parabolicsWithLevi std` at \(M,M'\), respectively.

First transport \(J\) to \(S'\). The maps `x.push` and `x.pull` conjugate decompositions
by \(\tilde x\) and its inverse. `Lift.Transports.mem_parabolicsWithLevi_iff` identifies
membership in \(S\) with membership in \(S'\) on corresponding decompositions.
On transported pairs `x.conjFamily J` acts by \(L(\tilde x)J_s L(\tilde x)^{-1}\).
The inclusion \(\tilde x\in K\) lets left translation preserve flatness in the compact
picture, so the conjugate family is meromorphic there. The measure theorem gives exactly
the equality of lower integrals for functions matching on conjugate quotient classes,
with `unitaryArthurMeasure F E b n μF` on both sides. With the Borel structures of the
statement, `SameLeviFamily.RealizesOn.conj` thus transfers the integral realization to \(S'\).

For the scalar factors, `frame_faithful` follows from injectivity of the underlying matrix
map and its compatibility with identity and multiplication. The theorem
`normalizingFactor_frameWeightData_transport` uses this faithfulness, the Tits matrix
and the split-center condition to reindex the product over separating Levis and then the
product over weights. The exponents agree by `blockExponent_weightTransport`, and the
inverse permutation in the transported pairs cancels the permutation of the weights.
Consequently `normalizedValueConjugation` compares the normalized values of \(J\) and
`x.conjFamily J` with the required factors.

Finally `SameLeviFamily.normalizedValue_eq_of_realizesOn` compares `x.conjFamily J` and
\(J'\) on \(S'\). For each pair, meromorphic comparison of their realizations gives
equality where both analytic denominators are nonzero, even when the realization opens
are disjoint. Finiteness of \(S'\) gives a single dense open set of agreement for all
pairs. Restricting the witnesses for a normalized value to this set gives equality of the
two value predicates and hence of the chosen values, including the default when no
witness exists.

## Compact subgroups and flat sections

For \(Q\in S\) the statement supplies \(G=Q.P\,K\). The continuous block valuation
`unitaryBlockValuation F E b c` is trivial on the Levi projections of \(Q.P\cap K\).
Indeed, closedness of the standard parabolics and continuity of their Levi projections
pass to conjugates. The projected valuation maps this compact subgroup continuously to
a discrete torsion-free group of integer vectors, so its image is finite and trivial.
Lean applies `parabolicsWithLevi_valuation_projection_eq_one` with
`continuous_unitaryBlockValuation` from `ProjectionValuationCompact`. These facts give
flat extensions of sections. Conjugation transports the decomposition and the valuation
condition to \(S'\) with valuation \(H\circ x.\mathrm{levi}^{-1}\), where \(H\) is the
source block valuation.

Admissibility gives smoothness of \(\pi\). Pulling back each open stabilizing subgroup
along the inverse Levi isomorphism proves smoothness of `x.act π`. The standard Levi
\(M'\) is closed by `isClosed_levi`, using the continuous projection of a closed standard
parabolic. Thus `Plancherel.StandardIntertwining.compactCofinal` gives a compact open
subgroup inside each open subgroup of \(M'\), as required for the comparison.

## Finiteness of the target set

`finite_parabolicsWithLevi` works for any standard Levi \(M\) and is applied at \(M'\).
Given \(Q\) with Levi \(M\), membership supplies a cut \(d\) and \(g\) with
\[
Q=g(\mathrm{std}\ d)g^{-1},\qquad M=gM_dg^{-1}.
\]
It is \(g^{-1}\) that carries \(M\) to \(M_d\). By `Unitary.Transporter.classify`,
its matrix is a Tits matrix for a signed permutation times the matrix of \(m\in M\).
For each realized pair of cut and signed permutation, choose a transporter \(g_0\)
from \(M\) to \(M_d\) with that same Tits factor and right factor \(m_0\in M\).
The injective matrix map gives \(g^{-1}=g_0t\) with \(t=m_0^{-1}m\in M\).
Thus the chosen inverse is \(g_0^{-1}=tg\). Conjugating the standard decomposition
by \(g_0^{-1}\) gives the pair \((Q.P,Q.N)\), since \(t\) belongs to \(Q.P\)
and normalizes \(Q.N\). The range of these pairs is finite by `finite_cuts` and
`finite_signed`, and `LeviParabolic.ext_of_eq` recovers \(Q\) from the pair.
