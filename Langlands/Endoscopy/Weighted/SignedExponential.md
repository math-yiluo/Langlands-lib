# Exponentiation in the signed complex

In the approach to the normalization comparison of Mœglin–Waldspurger I.6.3 (13) developed here, the logarithmic pairing uses an enlarged dual complex. `RootSigns.Exponential` gives the elementary compatibility needed to use an original exponential $p$ and a scalar exponential $w$ on this enlargement. It requires equivariance of $w$ and commutation with the specified roots and coroots.

`aux` applies $w$ to each coordinate. Equivariance gives `act`. Applying $p$ to a selected product of coroots gives the corresponding product after applying `aux`. This proves compatibility with the cochain correction `left`. Compatibility with the point correction `right` follows from root evaluation and equivariance of $p$. Thus taking the product of $p$ and `aux` in both degrees defines the map `full`. The differential acts by the identity on the new coordinates, and regularity in the common enlargement uses only the original cochain.

`surj₀` and `surj₁` lift original and scalar coordinates independently under the corresponding surjectivity hypotheses. Reversing the selected roots and coroots preserves compatibility by inversion. `change₀` and `change₁` show that the two maps on enlarged tori commute with the chamber change, using the same selected product and root evaluation identities.
