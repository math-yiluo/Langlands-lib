# Proof of the tests for the generated family

`weakFamily` proves [`WeakFamilyStatement`](WeakFamily.md). Its inputs are
the prescriptions on individual generators, the image rules and the
coordinates on repeated isotypic summands. It constructs the fields of
`Spectrum.Tests`, including the inherited `Setting.ArchTests`.

## Isolated constituents and type

`count_iso` proceeds by induction on a multiset supported on the seed.
Appending a block increases the count of an isolated constituent by one
if and only if the new block is its parent. This uses both isolation and
the absence of repetitions within the parent. Thus counting after
localization and expansion gives the multiplicity of the parent. For an
elliptic sum containing it, that count is one. The opposite-type rule
would make it even. Consequently a simple competitor must have the type of
each such parent.

In the unitary case an isolated angular character is available for every
parent at every place. This forces the sign of the localized datum and
then equality of simple data. For Arthur, if a rank-one generator occurs,
choose its marked place. The sign it forces applies to all occurring
rank-one generators because these are orthogonal. The higher ranks have
isolated planes there. Without rank-one generators any place works. The
global image rule then forces equality of dual shapes. These conclusions
exclude the competitors in test (b), including for unbounded lifts.

## Regular components

If every multiplicity in every factor were at most one, evenness in the
opposite factor would make that multiplicity zero. Each total would then
be at most one. Since each generator is fixed by duality this would give
ellipticity. Hence a nonelliptic sum has an axis from a factor with
multiplicity at least two.

At a place detecting this parent, take a component projecting to the local
identity. In the only possible reflection case, the determinant read on the
local quotient is trivial. The action formula therefore fixes the whole
axis in all cases. The proof embeds the positive integers into the complex
units, so the injective axis has infinite range. This contradicts finiteness
of the fixed set for a regular element. In the unitary case every place
detects the parent, giving the stronger quantifier in (c).

Finally total complexity supplies nonsplitting. A singleton family member
would have the degree of its sole generator, strictly below the fixed
degree. This disposes of (a) at that degree.
