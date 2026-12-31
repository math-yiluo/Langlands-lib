# Genericity from one ordered splitting per component

`OrderedValueStatement` isolates the information about the two smaller
packets used in the proof of AGIKMS, Appendix D.3, pp. 183–185, for the
classical case of Theorem D.1.2 and Corollary D.1.3, pp. 180–181. It is
a conditional calculation for a packet table over a nonarchimedean
local field of characteristic zero.

Fix a tempered key \(x\), a connected packet \(X_x\) and a Whittaker
datum \(w\) on its group. `LowerUnique x y` asks for a unique index
admitting a nonzero Whittaker functional at each datum on the packet at
\(y\), provided the key is tempered and its standard dimension is smaller.
It imposes no condition on the component character of that index.

An `OrderedWitness` for a sign consists of a transfer and a choice of
ordered splitting, membership of both keys in the family, one realization
of their external tensor products, `LowerUnique` for both keys, the
product character relation `ProductECR` at \(w\), and `TableOrderedInputs`
for this realization. Those inputs include the three packet charts,
character germs, the tensor expansion, symmetries, orbital hypotheses,
Whittaker data and the normalized transfer tests for compatible
coordinates. In particular the source `AtOrbit` already requires
proportionality of Whittaker functionals on each member. The conclusion
`AtMostOne` records that same individual bound.

For a connected sign of nonzero class with such a witness, `SplitValue`
gives the equation

\[
  \sum_{i\in X_x}
  {\bf 1}_{\operatorname{Hom}_{U_w}(\pi_i,\chi_w)\ne 0}
  \langle \bar c,\pi_i\rangle_w=1
\]

at every lift \(c\) in the connected label group mapping to that class.
Here \(\bar c\) is its image in the packet's finite component group.
This first assertion needs no packet cardinality hypothesis.

For a packet with more than one member, suppose that for every nonidentity
\(c\) there is a connected sign of nonzero class lifting the image of \(c\)
and admitting an `OrderedWitness`. Then `GenericAt` holds at \(w\), in
addition to `AtMostOne`. Exactly one member is generic, and its component
pairing is identically one. This implication leaves the construction of
the witnesses and the singleton case separate.
