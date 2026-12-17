# Neutralization and change of parameter

`SectionGerbeCoherenceStatement` expresses the compatibility with restriction
implicit in the description of the regular quotient in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §2.2, Proposition 2.2.1, p. 31.
It isolates a claim about actions on schemes. A smooth affine group acts
on a separated scheme \(Z\) with invariant \(\chi:Z\to C\). A section
\(\varepsilon\) factors through an equivariant open \(R\) via \(s\), and the
orbit map of the section covers \(R\) smoothly and surjectively.

Write \(H\) for the stabilizer over the section. On each scheme \(X\)
over \(C\), `SectionGerbeCoherence` gives a fully faithful functor from
\(H_X\)-torsors to objects of the quotient of \(R\) by the group. Its
essential image consists of the objects with invariant the given map to
\(C\). The functor comes with natural equivariant maps of the input torsors
to the frames over the chosen section.

For every \(f:X\to Y\) over \(C\), induction after restriction is naturally
isomorphic to restriction after induction. The comparison preserves the
frame maps after projection to \(Y\). The unit and composition equations
refer to the canonical torsor and quotient pullback isomorphisms. These
conditions describe a morphism of groupoid-valued pseudofunctors on the
big site of \(C\) with the specified fibrewise image.
