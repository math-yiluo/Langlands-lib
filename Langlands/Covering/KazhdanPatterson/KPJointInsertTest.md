# Smoothness and central covariance under ordered insertion

`kpJointInsertTest` bundles the output of `kpTraceInsertWord` as a
Schwartz–Bruhat function. Each letter averages left translates with a
continuous compactly supported weight and a continuous translation map.
The integrating measures are finite on compact sets. The target is a
Hausdorff topological group.

The argument for `kpTraceInsertWord.schwartz` uses `kpTrace_local_right_level`
to find a common open neighborhood of the identity whose elements preserve
the initial function by right multiplication. The same elements preserve
every successive integral by associativity, as shown in
`kpTraceInsertWord.right_invariant`. Translating the neighborhood to
an arbitrary point proves local constancy. Compact support follows from
`kpTraceInsertWord.test`.

Independently, `kpTraceInsertWord.covariant` transports a scalar law for left
multiplication by a central element. At each step the element commutes past
the integrating translation and the scalar comes out of the integral. This
applies in particular to the inverse coefficient character on a finite cover.
