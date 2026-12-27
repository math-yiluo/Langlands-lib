# Changing the frame of a trivial torsor

This derives the exactness needed for the rigidification in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §4.5.6 and Proposition 4.5.7, pp. 62–63.
Work at a field-valued parameter with a marked point and a smooth affine
commutative coefficient group. Write $Y$ for the curve over the parameter
field, $J$ for the induced group on $Y$, $M$ for its fibre at the mark and
$F$ for the presheaf of isomorphism classes of framed torsors.

`Framing.unitClassHom` sends a point of $M$ to the trivial torsor equipped
with the corresponding frame. It is multiplicative because the balancing
identity for the contracted product identifies the pair of frames $(a,b)$
with $(1,ab)$. The unit isomorphism takes $ab$ to the latter representative.
`unitClassHom_natural` follows from the restriction comparison for the
framed trivial bundle.

`unitClassHom_eq_one` identifies the kernel on **each** test $T$. It consists
of values at the mark of sections of $J$ on $T\times Y$. Indeed, a framed
isomorphism from the unit is given by a section with the prescribed value.
The proof transports sections between the two pullback descriptions of the
curve, using `eval_section` in one direction and the pullback projections
in the other.

Given an `UnframedPicardRepresentation` $P$, the composite $M\to F\to P$
is trivial by `projectionHom_unitClass`. The second map is the
[projection forgetting the frame](FramedClassProjection.md).
`cover_unitClass` shows that a class in its kernel is **fppf locally** in
the image of $M$. It uses `UnframedPicardRepresentation.cover_of_trivial`
to obtain local sections of the underlying bundle. Each section gives a
trivialization, and transporting the given frame back along this
trivialization produces the required point of $M$. These statements use
neither a representation of $F$ nor injectivity of marked evaluation.
