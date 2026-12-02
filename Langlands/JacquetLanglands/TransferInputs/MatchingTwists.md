# Character twists at a matched pair of local groups

Twisting an admissible representation by a character `χ` with open kernel multiplies its local
character value at `g` by `χ g`. This formula is the Library theorem `HasCharacterValue.twist`
(module `Langlands.Representation.Character.CharacterValueTransport`), which this module imports;
the two-place reduction applies it on both first-place groups.

The determinant of a split element and the reduced norm of a corresponding division element
agree by comparison of the constant terms of their characteristic polynomials. The reduced
norm is continuous since it is polynomial in finite basis coordinates. On scalar units it is
the reduced-degree power, so twisting a division representation by a character of the reduced
norm modifies its scalar character by that power of the twisting character. On the split
group, a unitary character twist preserves the norms of the smooth matrix coefficients on the
central quotient and hence square-integrability.

These identities implement the determinant and reduced-norm twists in the two-place
globalization route from Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales
simples p-adiques*, §B.1.g–h (printed pp. 81–82).
