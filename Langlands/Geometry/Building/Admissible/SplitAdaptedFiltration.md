# Root filtration transport from a split special point

`filtration_le_comap_sharpFixer_of_special` proves the root-group step of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Lemma 14.8.2
(printed pp. 506–507). It compares depth-zero root groups at arbitrary real
translates in charts whose tori form a commuting square.

A nonidentity point of value zero at the source special point has a nonzero
field coordinate `t₀` on a split root line. Its image lies in the target
restricted root group and fixes the target apartment point. The comparison of
restricted root fixers gives its ordered product with depth-zero target
coordinates. The coroot and `splitRootLinePoint_orderedProduct_scale` then
give the target coordinates of the image of a point with nonzero coordinate
`t` by multiplying each coordinate by `(t / t₀)^m`, where `m` is the positive
integer by which that target root restricts to the source root.

The source root value at `t` is the order of `t / t₀`. For a target factor,
its order increases by `m` times this order, and translation changes its
value by `m` times the source root's evaluation on the translation vector.
Thus membership in the translated source filtration implies membership in
every translated target factor filtration. Their product lies in the
target sharp fixer. The zero coordinate maps to the identity.
