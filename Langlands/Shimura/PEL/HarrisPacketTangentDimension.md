# Dimension of the Harris tangent quotient

Let \(\mathfrak g_{\mathbb C}\) be the complexified Lie algebra of the
real similitude group and let \(\mathfrak k_{\mathbb C}\) be the
complexified Lie algebra of the Hodge centralizer.
`finrank_archimedeanTangent` proves
\[
\dim_{\mathbb C}\bigl(\mathfrak g_{\mathbb C}/\mathfrak k_{\mathbb C}\bigr)
=2(n-1).
\]
For the archimedean pair underlying this quotient, see Kottwitz,
*On the \(\lambda\)-adic representations associated to some simple
Shimura varieties*, p. 659.

The linear map `offBlockCoordinates` reads the column and the row between
the blocks of sizes \(n-1\) and \(1\) at the distinguished archimedean place
in the complex Lie algebra chart. Matrices in the image of
\(\mathfrak k_{\mathbb C}\) commute with the signature matrix there.
The entries in the selected column and row therefore vanish, since they
join indices of opposite signature. The map descends to the quotient.

Given a tuple of pairs of complex coordinates, place the first coordinates
in the off-block column and the second coordinates in the off-block row.
Take zero for all other matrix entries and for the common multiplier
coordinate. The inverse chart gives a preimage, so the descended map is
surjective. Its codomain has dimension \(2(n-1)\). This gives the lower
bound, and `finrank_archimedeanTangent_le` supplies the upper bound.
