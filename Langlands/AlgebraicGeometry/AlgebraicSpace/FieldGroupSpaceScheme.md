# Smooth separated group spaces over arbitrary fields

`FieldGroupSpaceSchemeStatement` gives scheme representability of a
separated algebraic space over a field with an actual presheaf of groups
and a smooth quasi-compact atlas. Its representing scheme is smooth,
separated and quasi-compact over the field.

The proof changes base to the algebraic closure. The pulled-back atlas
remains smooth and quasi-compact. One schematic open and its group
translates provide the representation over the closure. Yoneda equips
the representing scheme with a group structure, and the original group
presheaf supplies the Čech datum. `fieldSmoothGroupSchemeDescent` produces a
solution. The descended atlas comparison identifies the solution with the
original presheaf and yields the claimed representation.

This is the smooth finite-type case of the Stacks Project formulation.
The retained source `stacks-group-algebraic-spaces-fields-2026-11-01`
(SHA-256 `8d652c67cd0a05469ce5a92e9dd8eb8428b4911b43e6d6d6c8e2541f3361734f`)
contains Lemma 79.10.2 in `0B8D.html`.
[Stacks Project, Lemma 79.10.2 (0B8F)](https://stacks.math.columbia.edu/tag/0B8F)
