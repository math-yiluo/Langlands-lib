# Normalizations and uniqueness of the correspondence

`CoverDatum.existsUnique_correspondence` is the torsor step of Kaletha's Theorem 3.4.3. It uses the topological exact sequence, ordinary torus correspondence, ζ compatibility, the cochain formulas, local constancy of the action and existence of continuous χ-data.

Fix one set of continuous χ-data and one Weil choice. The character formula supplies the base genuine character, and the parameter formulas give a base lift in each gauge. In every gauge `ParameterTorsor.exists_graph` identifies the two torsors using these base points.

For a second set of χ-data the quotient by the base data is ζ-data. Its ordinary cocycle has the predicted character by ζ compatibility. The change of χ-data formula identifies this cocycle with the ratio of the parameter coordinates up to an ordinary boundary, which accounts for an arbitrary second Weil choice. The graph formula and the character twist formula therefore give the required normalization for every choice.

Squaring the base data gives ζ-data. In the parameter product the gauge change squares to $1$ and each tensor point is multiplicative in its scalar. In the character product the extra sign also squares to $1$. Thus ζ compatibility gives the square formula on the chosen pair. The graph lemmas give the full product and ordinary twist formulas.

The transition equivalence between the two twisted groups sends a lift to the prescribed lift in the new gauge. Its ratio to the new base lift agrees with the old ratio up to the boundary supplied by the cochain comparison. The ordinary correspondence identifies the corresponding characters, proving transition compatibility. Finally normalization specifies the image of the base character, and the ordinary twist property determines the map everywhere.
