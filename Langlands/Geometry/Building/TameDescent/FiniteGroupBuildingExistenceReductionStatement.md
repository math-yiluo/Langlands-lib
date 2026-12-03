# Reduction of the existence of the fixed-point map

`Langlands.Geometry.Building.FiniteGroupBuildingExistenceReductionStatement.{u}`
states the implication from `ThetaFixedApartmentStatement.{u}` and
`ThetaFixedPointTorusStatement.{u}` to
`FiniteGroupBuildingExistenceStatement.{u}`. The last is the existence
part of Kaletha–Prasad Theorem 12.7.1(1) over \(K = F^{\mathrm{ur}}\),
in the reduced setting of KP 12.3.2.

The first premise describes the fixed apartment of the maximal split
torus \(S\) of \(G = (H^\Theta)^0\). The points of \(B(H)\) fixed by
\(\Theta\) and by the bounded part \(S(K)^1\) are the image of an
injective chart \(x \mapsto h \cdot a(x)\) of the apartment of \(S\).
This chart is equivariant for the normalizer of \(S\), and its linear
part is induced by a homomorphism of tori compatible with
\(G \to H\). The second premise says that every \(\Theta\)-fixed point
is fixed by the bounded part of a \(G(K)\)-conjugate of \(S\). The
module states the implication and does not prove it; the module
`FiniteGroupBuildingExistenceReduction` proves it.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), proof of
Theorem 12.7.1, printed pp. 458–459 (PDF pp. 489–490), read with the
authors' *Corrections and additions* (1 November 2024), Chapter 12,
PDF pp. 47–48. The two premises correspond to Propositions 12.1.4,
12.4.1 (corrected) and 12.4.6, and to Propositions 12.2.4 and 12.3.1,
as explained in their statement modules.

KP identify the maximal parahoric subgroups of \(G(K)\) with the maximal
"parahoric" subgroups through Proposition 12.6.1. The reduction obtains
the corresponding vertex property differently. A fixed point of the
image of a vertex one-stabilizer that is also fixed by \(\Theta\) lies
in the fixed apartment, and Corollary 7.4.8 (printed p. 257, PDF
p. 288) pins it to the vertex. The
reduction is thus a derived organization of the proof of Theorem 12.7.1.
