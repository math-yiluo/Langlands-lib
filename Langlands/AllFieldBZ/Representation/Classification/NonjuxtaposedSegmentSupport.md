# Shifted support with no juxtaposed endpoints

`residualContent` models the two choices for each segment in the support
calculation of a derivative. It keeps the original segment or removes its
last member, giving empty content for a shortened singleton. The proof
`content_map_twist_add_bases` sums the shift identities of `SegmentContentShift`
over all positions. The shifted residual multiset plus all original
beginnings equals the original content plus the shifted ends of unshortened
segments. Containment of the shifted residual multiset in the original
content therefore forces each shifted end of an unshortened segment to be
an original beginning. If no such match exists, every segment is shortened
and `sum_orders_eq_sum_ranks` identifies the sum of the selected derivative
orders with the sum of the cuspidal ranks.

This is the support obstruction in Zelevinsky (1980), §4.5, printed
p. 185, `zelevinsky-1980-induced-ii`,
SHA-256 `663c79f2ee236626385d242d83107410c1a3291ba5584d4b8abee9cf8af428ac`.
