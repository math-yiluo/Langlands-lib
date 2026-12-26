# Lifting in open charts

`CongruenceLift.of_iso` turns an isomorphism on an open subscheme into
bijectivity for all tests mapping into the open. `BijectiveOn.chart`
restricts this condition to a chart. Both proofs use the adjunction between
composition of structure maps and pullback.

For `of_charts`, each member of an open cover has a mark mapping into the
global mark. On tests over a chart, agreement along the global mark implies
agreement along the local one by naturality of the adjunction. Flatness of
the test over the base implies flatness over the open chart through which
it factors. The adjunction transports the unique lift over the chart back
to the original base, and `of_cover` glues these lifts. The global mark may
thus contain the local marks with room to spare.
