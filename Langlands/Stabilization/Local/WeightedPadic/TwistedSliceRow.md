# A covariant distribution on a regular twisted orbit

`SliceTopology.regular_row` uses the left action by inverse conjugators to agree with forward twisted pullback on tests. Properness of the semisimple orbit map gives closedness of the orbit. Apply `TwistedSpanningProof.open_orbit_step` on that closed set with the whole space as the open neighborhood. The complementary support in the conclusion is empty, so any distribution with that support vanishes.

If the positivity condition on the stabilizer fails, this gives zero immediately. Otherwise the character has positive rational values on the stabilizer. Unitarity makes them all one. Consequently `orbital_support` applies to the neutral orbital integral, which is supported on this orbit and has the given point in its topological support. `orbital_pull` gives covariance. The second conclusion of the open orbit lemma yields proportionality to this integral. Division by the nonzero discriminant factor gives proportionality to the normalized row.

The local constancy of the source character and the density of regular points used with this result come respectively from smoothness of continuous complex characters and the regular conull theorem for Haar measure. No density assertion about orbital distributions is used.
