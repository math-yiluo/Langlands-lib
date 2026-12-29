# Affine reindexing of orbital classes

`heightCoordinatesStatement` proves `HeightCoordinatesStatement`. It uses
the definitions in `HeightCoordinates` and the component evaluation and
quotient separation results of `OrbitalExtensionProof` and
`SimultaneousTransferQuotient`.

Write \(u(y)=a+e(y)\) for the new height attached to an old height \(y\).
Injectivity of \(u\) identifies the two singleton multipliers at each group
element. The map `restoreTest` keeps the underlying function, so is
injective. Given an old test, the same function at the same level works in
the new chart. Indeed, at any new height \(x\) its cut is the old compact
cut at \(e^{-1}(x-a)\). This proves surjectivity.

On a representative of a new almost compact class, the same singleton
identity identifies the two slices as compact tests. Passing to compact
classes proves the component formula, since both charts use the same
compact orbital forms. Evaluate that formula at the orbital index whose
height was used for the component. `OrbitalChart.eval_component` gives
preservation of the almost compact evaluation since both point multipliers
are one. Orbital separation now proves injectivity of `restoreClass`, and
lifting a representative by surjectivity of `restoreTest` proves its
surjectivity.

For the compact inclusion, both composites send a representative to the
class of the same function. Applying the component formula at the image of
an included test gives the restriction formula. Applying `restoreTest` to
the chosen output representative keeps its level and sends its class to
the required restored class.
