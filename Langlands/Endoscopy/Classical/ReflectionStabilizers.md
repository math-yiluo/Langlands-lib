# Galois stabilizers of the transverse roots

`Splitting.torusAction` realizes the diagram action of `ReflectionRoots`
on the cocharacter coordinates. An element of the absolute Galois group of
$F$ acts trivially if it fixes the diagram field pointwise and by
`starAction` otherwise. For the outer forms the fixing subgroup has index
two by the degree hypothesis and Galois correspondence. Hence the rule is
multiplicative by `star_twice`. For split groups `starAction` itself is the
identity.

`characterStabilizer` takes the subgroup preserving the values of a
character on all cocharacters. For the chosen simple lift of a transverse
root, `simpleStabilizer` specializes the root calculation `stabilizer` to
this Galois action. It gives the whole group for a fixed node and the
pointwise fixing subgroup of the diagram field otherwise.
`sumStabilizer` gives the whole group for the sum of the lift and its
diagram transform, since these are either unchanged or interchanged.

Applying infinite Galois correspondence gives the following description
of the fields used in `Splitting.fields` for each inverted root.

* `sl_fixedField` identifies the field in `sl` with the fixed field of
  the simple root stabilizer. It is $F$ for a fixed node and the
  quadratic diagram field for an exchanged pair of unlinked nodes.
* `su_fixedFields` identifies both fields in `su` for a linked pair.
  The stabilizer of the sum gives $F$, and that of the chosen simple
  root gives the quadratic diagram field.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7 pp. 25–26. This derives the rank-one fields entering the two
products for $\lambda(w)$ from the action on the absolute root data.
