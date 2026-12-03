# Absolute specialness for finite separable scalar extension

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Definition 7.11.1(2), printed p. 278 (PDF p. 309), call a reduced
building point absolutely special when its image is special over
every finite separable extension. Section 7.11 constructs the
embeddings using unramified descent over a discretely valued
Henselian field with perfect residue field.

`FiniteSeparableBuildingExtension` supplies the map for one field:
the integer-valued target building of the actual base-changed
group, an injective map of the reduced buildings, and equivariance
under extension of rational points. It records a surjective
integer valuation on the extension and the positive ramification
factor by which the integer orders compare on the base field.
In multiplicative notation the comparison raises the original
value to the power \(e\). Henselianity makes the extended valuation
unique up to normalization.

`FiniteSeparableBuildingExtensions` supplies these data for each
finite-dimensional separable field extension, with the original
building fixed. This is the input supplied by the scalar-extension
construction. The predicate `IntegerValuationBuildingData.IsAbsolutelySpecial`
requires ordinary specialness of the image in each target building,
using that building's existing `IsSpecialPoint`. The definition
applies to a supplied family of embeddings. The Henselian and
perfect-residue hypotheses enter the construction and comparison
of those embeddings.

The quantifier includes \(k/k\). With the identity-extension
comparison for the family, evaluating the predicate at \(k\)
proves that the original point is special. Evaluating it at a
given finite Galois splitting field proves specialness in that
extension. Because each embedding is equivariant, absolute
specialness is invariant under the original rational point group.

`IsAbsolutelySpecialEnlarged` uses the reduced projection of the
enlarged point. The central coordinate is unrestricted.
