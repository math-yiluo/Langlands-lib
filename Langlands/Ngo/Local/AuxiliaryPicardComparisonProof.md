# Recovering the auxiliary isomorphism from the finite boundary

`Langlands.Ngo.Local.auxiliaryPicardComparison` proves
`AuxiliaryPicardComparisonStatement`, a comparison for Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§3.9.5–6, pp. 51–52.

Write \(d:M\to M_1\) for the map on cocharacter coinvariants. The proof
uses the two given realizations of the component quotients by loops,
compatible character evaluations and the inclusion \(\ker q\subseteq\ker d\),
where \(q\) is the original component quotient.

First, every torsion element of \(M_1\) lies in the image of \(d\). Indeed,
`quotientCochar` is invariant under the auxiliary Weyl action, including
the inverses appearing in `cocharacterRep`. Its map on coinvariants
therefore sends torsion to zero in the torsion-free dual of the root
lattice. For a representative \(b\) of the torsion class,
`splitCochar` now expresses \(b\) as the image of `retractCochar D b`.

Let \(q,q_1\) be the two component quotients. `torusQuotientComponents`
gives the open and closed geometric embedding and the injection \(F\)
on components. For each class \(m\in M\), choose a representing loop.
`auxiliaryCameralClass` computes the class of its image, and extension
of the corresponding Picard point is represented by that image loop.
Thus \(F(q(m))=q_1(d(m))\).

An element of \(\ker q_1\) is killed by the cardinality of this finite
kernel. Write it as \(d(m)\) by the first step. Injectivity of \(F\)
forces \(q(m)=1\), hence \(d(m)=0\) by the kernel hypothesis. Thus
\(q_1\) has trivial kernel and is surjective by hypothesis, so it is
bijective.

If \(q_1(t)\) lies in the image of \(F\), surjectivity of \(q\) writes
it as \(F(q(m))\). The commuting square and injectivity of \(q_1\) then
give \(t=d(m)\). Conversely, \(q_1(d(m))\) belongs to the image by the
same square. The equality of component images for the full and relative
identity models follows from `torusQuotientComponents` using the
connected generic fibre.
