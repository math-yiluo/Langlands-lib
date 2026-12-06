# Principalization of ideals and their supports over ℂ

`IdealPrincipalizationStatement` states a consequence of Kollár's
Theorem 35 over ℂ with empty initial boundary. It applies to a smooth
finite-type complex scheme and a quasi-coherent ideal sheaf whose support is
nowhere dense. Here the support is the closed zero locus, called the
cosupport in Kollár's theorem. For an ideal on a smooth finite-type complex
scheme, density of its complement means that the ideal is nonzero at the
generic point of every irreducible component.

The conclusion supplies a finite blow-up sequence and takes the smoothness
of its centres from clause (1). By Definition 25, Kollár's clause (1) also
requires each centre to have simple normal crossings with the preceding
total exceptional set, including when the initial boundary is empty.
Smoothness of the final scheme follows by iterating blow-ups of smooth
schemes in smooth centres. Clause (2) supplies the local coordinate monomial
form in `IsStrictNormalCrossingsIdeal`, and clause (3) gives the isomorphism
over the complement of the original support.
[Kollár, *Resolution of Singularities – Seattle Lecture*, Note 16(1)–(2), Definitions 24–25, and Theorem 35(1)–(3)](https://arxiv.org/abs/math/0508332v3).

`principalization_of_idealPrincipalization` derives
`PrincipalizationStatement` from this ideal form. Given a dense open `V`, it
takes the vanishing ideal of its closed complement. The complement of that
ideal's support is `V`, so the ideal form supplies a sequence with smooth
final scheme and an isomorphism over `V`. The target is locally Noetherian
because it is locally of finite type over ℂ, and `BlowupSequence.isProper`
gives properness of the composite. The support of the extended ideal is the
inverse image of the original support. Its open complement is therefore
the inverse image of `V`, and the strict normal crossings ideal comparison
identifies that open inclusion as a strict normal crossings complement.
